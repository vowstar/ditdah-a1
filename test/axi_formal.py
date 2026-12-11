#!/usr/bin/env python3
# SPDX-FileCopyrightText: 2026 Huang Rui <vowstar@gmail.com>
# SPDX-License-Identifier: MIT
"""Open-source yosys-slang + SBY formal proofs for split-MMIO, write-combining,
multi-port interleaved memory, and coherent DMA units.
"""

from __future__ import annotations

import argparse
import copy
import json
from pathlib import Path
import re
import subprocess
import sys
from time import monotonic

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "test"))
from cluster import base_cluster_config
from cluster_ring import ring_config
from formal_slang import formal_jobs, run_slang_sby_parallel


def build_unit(cfg: dict, top: str, out_dir: Path) -> tuple[Path, float]:
    t0 = monotonic()
    out_dir.mkdir(parents=True, exist_ok=True)
    cfg_path = out_dir / "config.json"
    cfg_path.write_text(json.dumps(cfg, indent=2) + "\n")
    rtl_dir = out_dir / "rtl"
    subprocess.run(
        [
            "build-ditdah-a1",
            "--top", top,
            "--config", str(cfg_path),
            "--no-trace",
            "--formal-layers",
            "--output", str(rtl_dir),
        ],
        check=True,
        cwd=ROOT,
        stdout=subprocess.DEVNULL,
    )
    return rtl_dir, round(monotonic() - t0, 3)


def _mutate_first(path: Path, pattern: str, repl: str) -> str:
    text = path.read_text()
    new_text, count = re.subn(pattern, repl, text, count=1)
    if count != 1:
        raise RuntimeError(f"Negative-control mutation failed on {path.name}: {pattern}")
    return new_text


def main() -> int:
    parser = argparse.ArgumentParser()
    parser.add_argument("--output", type=Path, default=Path("result/axi-formal"))
    parser.add_argument("--jobs", type=int, default=formal_jobs(4))
    parser.add_argument("--exclude", action="append", default=[], help="Skip task tags matching exact name")
    args = parser.parse_args()
    out_root = args.output.resolve()
    out_root.mkdir(parents=True, exist_ok=True)
    t_total = monotonic()

    gen_times: dict[str, float] = {}

    # 1. WriteCombiner (AXI256)
    cfg_wc = {
        "hartCount": 1, "axiDataBits": 256, "virtualAddressBits": 0,
        "iCacheBytes": 0, "dCacheBytes": 0, "l2CacheBytes": 0, "pmpEntries": 0,
        "enableAxiWriteCombine": True,
    }
    wc_rtl, gen_times["WriteCombiner"] = build_unit(cfg_wc, "DitDahA1WriteCombiner", out_root / "wc")

    # 2. SharedCache (AXI256, 128 KiB L2)
    cfg_sc = {
        "hartCount": 1, "axiDataBits": 256, "virtualAddressBits": 0,
        "iCacheBytes": 0, "dCacheBytes": 0, "l2CacheBytes": 131072, "pmpEntries": 0,
    }
    sc_rtl, gen_times["SharedCache"] = build_unit(cfg_sc, "DitDahA1SharedCache", out_root / "sc")

    # 3. CoherentLinkAxiBridge with split MMIO AXI (AXI256 + explicit external Device region)
    cfg_br = base_cluster_config(harts=4, l2_bytes=131072, vector=False)
    cfg_br["memoryRegions"] = list(cfg_br["memoryRegions"]) + [
        {"base": "536870912", "size": "65536", "readable": True, "writable": True,
         "executable": False, "atomic": False, "device": True, "dataCacheable": False},
    ]
    cfg_br.update(axiDataBits=256, enableSplitMmioAxi=True)
    br_rtl, gen_times["AxiBridgeSplitMmio"] = build_unit(cfg_br, "DitDahA1CoherentLinkAxiBridge", out_root / "br_split")

    # 4. DmaCoherenceBridge (AXI256, 16-hart ring config)
    cfg_dma = ring_config(harts=16, l2_bytes=262144, l3_bytes=0, vector=False)
    cfg_dma.update(axiDataBits=256, axiMemPorts=4, enableCoherentDmaPort=True)
    dma_rtl, gen_times["DmaCoherenceBridge"] = build_unit(cfg_dma, "DitDahA1DmaCoherenceBridge", out_root / "dma")

    # 5. SingleClusterDmaCoord (4-hart single cluster, axiMemPorts=2)
    cfg_scdma = base_cluster_config(harts=4, l2_bytes=131072, vector=False)
    cfg_scdma.update(axiDataBits=256, axiMemPorts=2, enableCoherentDmaPort=True)
    scdma_rtl, gen_times["SingleClusterDmaCoord"] = build_unit(cfg_scdma, "DitDahA1SingleClusterDmaCoord", out_root / "scdma")

    # 6. HomeNode with enableCoherentDmaPort=true (16-hart ring, snoop filter)
    hn_rtl, gen_times["HomeNodeDma"] = build_unit(cfg_dma, "DitDahA1HomeNode", out_root / "hn_dma")

    # 7. ClusterL2Bank (4-hart single cluster, 128 KiB L2: stale Release + single-cluster WB-snoop)
    cfg_l2 = base_cluster_config(harts=4, l2_bytes=131072, vector=False)
    l2_rtl, gen_times["ClusterL2Bank"] = build_unit(cfg_l2, "DitDahA1ClusterL2Bank", out_root / "l2_bank")

    # 8. ClusterCrossbar with executable non-dataCacheable Boot ROM (64B I$ burst fetch routing)
    cfg_xbar = base_cluster_config(harts=4, l2_bytes=131072, vector=False)
    cfg_xbar["memoryRegions"] = list(cfg_xbar["memoryRegions"]) + [
        {"base": "268435456", "size": "65536", "readable": True, "writable": False,
         "executable": True, "atomic": False, "device": False, "dataCacheable": False},
    ]
    cfg_xbar.update(
        coherentDataBits=128, axiDataBits=64, enableBurstRefill=True,
        enableUserMode=True, enableSupervisorMode=True,
        virtualAddressBits=39, enableSvpbmt=True, enableJtag=True, jtagIdcode=0xA126AFFF,
        debugBase="67108864",
    )
    xbar_rtl, gen_times["ClusterCrossbarBootRom"] = build_unit(cfg_xbar, "DitDahA1ClusterCrossbar", out_root / "xbar_bootrom")

    # Negative-control mutations (each must be caught with rc==2 + trace*.yw!)
    wc_sv = wc_rtl / "DitDahA1WriteCombiner.sv"
    wc_mut = _mutate_first(
        wc_sv,
        r"wire\s+downstream_ar_valid_0 =\s+idleFlush_layerCapture & passArNow_layerCapture & upstream_ar_valid;",
        "wire downstream_ar_valid_0 = idleFlush_layerCapture & upstream_ar_valid;",
    )
    br_sv = br_rtl / "DitDahA1CoherentLinkAxiBridge.sv"
    br_mut = _mutate_first(
        br_sv,
        r"wire \[55:0\]\s+mmioAxi_ar_bits_addr_0 = .*?;",
        "wire [55:0] mmioAxi_ar_bits_addr_0 = 56'h0;",
    )
    dma_sv = dma_rtl / "DitDahA1DmaCoherenceBridge.sv"
    dma_mut = _mutate_first(
        dma_sv,
        r"wire \[63:0\]\s+link_req_bits_addr_0 = curLineAddr;",
        "wire [63:0] link_req_bits_addr_0 = {curLineAddr[63:1], 1'b1};",
    )
    scdma_sv = scdma_rtl / "DitDahA1SingleClusterDmaCoord.sv"
    scdma_mut_snplock = _mutate_first(
        scdma_sv,
        r"inflightZero & ~clReqLocked",
        "inflightZero",
    )
    scdma_mut_drain = _mutate_first(
        scdma_sv,
        r"wire\s+drainBlock\s*=\s*[^;]+;",
        "wire drainBlock = 1'h0;",
    )
    scdma_mut_wait_stale_wb = _mutate_first(
        scdma_sv,
        r"gotSnpRsp & \(~expectSnpDat \| gotSnpDat\)\s*& drainBlock_layerCapture_0 & ~\(setWaitStaleWb_\d+ \| setWaitStaleWb_\d+\)",
        "gotSnpRsp & (~expectSnpDat | gotSnpDat)",
    )
    l2_sv = l2_rtl / "DitDahA1ClusterL2Bank.sv"
    l2_mut_rel = _mutate_first(
        l2_sv,
        r"~\(cIsRelease_layerCapture & ~cReleaseOwnsL1_layerCapture\)",
        "~(cIsRelease_layerCapture & ~cHit_layerCapture)",
    )
    xbar_sv = xbar_rtl / "DitDahA1ClusterCrossbar.sv"
    xbar_mut_bootrom = _mutate_first(
        xbar_sv,
        r"coreReqBits_mem_fetch & ~coreReqBits_mem_write",
        "1'h0 & coreReqBits_mem_fetch & ~coreReqBits_mem_write",
    )

    tasks = [
        # Positive safety proofs
        dict(work_dir=out_root / "sby", rtl_dir=wc_rtl, top="DitDahA1WriteCombiner",
             tag="wc_prove", mode="prove", depth=14, expect_pass=True),
        dict(work_dir=out_root / "sby", rtl_dir=wc_rtl, top="DitDahA1WriteCombiner",
             tag="wc_cover", mode="cover", depth=14, include_safety=False, include_cover=True, expect_pass=True),
        dict(work_dir=out_root / "sby", rtl_dir=sc_rtl, top="DitDahA1SharedCache",
             tag="sc_bmc", mode="bmc", depth=8, expect_pass=True),
        dict(work_dir=out_root / "sby", rtl_dir=sc_rtl, top="DitDahA1SharedCache",
             tag="sc_cover", mode="cover", depth=10, include_safety=False, include_cover=True, expect_pass=True),
        dict(work_dir=out_root / "sby", rtl_dir=br_rtl, top="DitDahA1CoherentLinkAxiBridge",
             tag="br_split_prove", mode="prove", depth=12, expect_pass=True),
        dict(work_dir=out_root / "sby", rtl_dir=br_rtl, top="DitDahA1CoherentLinkAxiBridge",
             tag="br_split_cover", mode="cover", depth=14, include_safety=False, include_cover=True, expect_pass=True),
        dict(work_dir=out_root / "sby", rtl_dir=dma_rtl, top="DitDahA1DmaCoherenceBridge",
             tag="dma_prove", mode="prove", depth=14, expect_pass=True),
        dict(work_dir=out_root / "sby", rtl_dir=dma_rtl, top="DitDahA1DmaCoherenceBridge",
             tag="dma_cover", mode="cover", depth=14, include_safety=False, include_cover=True, expect_pass=True),
        dict(work_dir=out_root / "sby", rtl_dir=scdma_rtl, top="DitDahA1SingleClusterDmaCoord",
             tag="scdma_prove", mode="prove", depth=12, expect_pass=True),
        dict(work_dir=out_root / "sby", rtl_dir=scdma_rtl, top="DitDahA1SingleClusterDmaCoord",
             tag="scdma_cover", mode="cover", depth=12, include_safety=False, include_cover=True, expect_pass=True),
        dict(work_dir=out_root / "sby", rtl_dir=hn_rtl, top="DitDahA1HomeNode",
             tag="hn_dma_bmc", mode="bmc", depth=10, expect_pass=True),
        dict(work_dir=out_root / "sby", rtl_dir=l2_rtl, top="DitDahA1ClusterL2Bank",
             tag="l2_bmc", mode="bmc", depth=16, expect_pass=True),
        dict(work_dir=out_root / "sby", rtl_dir=l2_rtl, top="DitDahA1ClusterL2Bank",
             tag="l2_cover", mode="cover", depth=14, include_safety=False, include_cover=True, expect_pass=True),
        dict(work_dir=out_root / "sby", rtl_dir=xbar_rtl, top="DitDahA1ClusterCrossbar",
             tag="xbar_bootrom_bmc", mode="bmc", depth=10, expect_pass=True),
        dict(work_dir=out_root / "sby", rtl_dir=xbar_rtl, top="DitDahA1ClusterCrossbar",
             tag="xbar_bootrom_cover", mode="cover", depth=8, include_safety=False, include_cover=True, expect_pass=True),
        # Negative controls (must fail with rc==2 + counterexample trace)
        dict(work_dir=out_root / "sby", rtl_dir=wc_rtl, top="DitDahA1WriteCombiner",
             tag="wc_neg_raw", mode="bmc", depth=8, mutated_files={"DitDahA1WriteCombiner.sv": wc_mut}, expect_pass=False),
        dict(work_dir=out_root / "sby", rtl_dir=br_rtl, top="DitDahA1CoherentLinkAxiBridge",
             tag="br_split_neg_mmio_cache", mode="bmc", depth=8, mutated_files={"DitDahA1CoherentLinkAxiBridge.sv": br_mut}, expect_pass=False),
        dict(work_dir=out_root / "sby", rtl_dir=dma_rtl, top="DitDahA1DmaCoherenceBridge",
             tag="dma_neg_srcid", mode="bmc", depth=8, mutated_files={"DitDahA1DmaCoherenceBridge.sv": dma_mut}, expect_pass=False),
        dict(work_dir=out_root / "sby", rtl_dir=scdma_rtl, top="DitDahA1SingleClusterDmaCoord",
             tag="scdma_neg_snp_cllock", mode="prove", depth=8, mutated_files={"DitDahA1SingleClusterDmaCoord.sv": scdma_mut_snplock}, expect_pass=False),
        dict(work_dir=out_root / "sby", rtl_dir=scdma_rtl, top="DitDahA1SingleClusterDmaCoord",
             tag="scdma_neg_drain_block", mode="bmc", depth=10, mutated_files={"DitDahA1SingleClusterDmaCoord.sv": scdma_mut_drain}, expect_pass=False),
        dict(work_dir=out_root / "sby", rtl_dir=scdma_rtl, top="DitDahA1SingleClusterDmaCoord",
             tag="scdma_neg_wait_stale_wb", mode="bmc", depth=8, mutated_files={"DitDahA1SingleClusterDmaCoord.sv": scdma_mut_wait_stale_wb}, expect_pass=False),
        dict(work_dir=out_root / "sby", rtl_dir=l2_rtl, top="DitDahA1ClusterL2Bank",
             tag="l2_neg_stale_release", mode="bmc", depth=14, mutated_files={"DitDahA1ClusterL2Bank.sv": l2_mut_rel}, expect_pass=False),
        dict(work_dir=out_root / "sby", rtl_dir=xbar_rtl, top="DitDahA1ClusterCrossbar",
             tag="xbar_neg_bootrom_bypass", mode="bmc", depth=6, mutated_files={"DitDahA1ClusterCrossbar.sv": xbar_mut_bootrom}, expect_pass=False),
    ]

    if args.exclude:
        excluded = set(args.exclude)
        tasks = [t for t in tasks if t["tag"] not in excluded]
    results = run_slang_sby_parallel(tasks, max_workers=args.jobs)
    report = {
        "totalSeconds": round(monotonic() - t_total, 3),
        "rtlGenSeconds": gen_times,
        "tasks": results,
    }
    (out_root / "axi_formal.json").write_text(json.dumps(report, indent=2) + "\n")

    print("\n=== AXI / Multi-Port / Coherent-DMA Formal Summary (ranked by uncached solver time) ===")
    for item in sorted(results, key=lambda r: r.get("uncachedSeconds", 0.0), reverse=True):
        print(
            f"  {item['tag']:26s} mode={item['mode']:5s} depth={item['depth']:2d} "
            f"cache={item.get('cache','?'):4s} uncached={item.get('uncachedSeconds',0.0):6.2f}s "
            f"wall={item.get('seconds',0.0):5.2f}s status={item['status']}"
        )
    print(f"Total elapsed: {report['totalSeconds']:.2f}s  ({len(results)} tasks)")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
