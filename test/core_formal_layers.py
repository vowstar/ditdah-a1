#!/usr/bin/env python3
# SPDX-FileCopyrightText: 2026 Huang Rui <vowstar@gmail.com>
# SPDX-License-Identifier: MIT
"""Open-source yosys-slang + SBY Formal-layer proofs and negative controls for
scalar backend, data cache, read queue, and two-stage translation units.
"""

from __future__ import annotations

import argparse
import json
from pathlib import Path
import re
import subprocess
import sys
from time import monotonic

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "test"))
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
    parser.add_argument("--output", type=Path, default=Path("result/core-formal-layers"))
    parser.add_argument("--jobs", type=int, default=formal_jobs(4))
    args = parser.parse_args()
    out_root = args.output.resolve()
    out_root.mkdir(parents=True, exist_ok=True)
    t_total = monotonic()

    gen_times: dict[str, float] = {}

    cacheable_ram = [
        {"base": "0", "size": "1048576", "readable": True, "writable": True,
         "executable": True, "atomic": True, "device": False, "dataCacheable": True},
    ]

    # 1. DataCache with earlyLoad + direct vector dropSet probe
    cfg_dcache = {
        "hartCount": 1, "virtualAddressBits": 0, "iCacheBytes": 0,
        "dCacheBytes": 8192, "dCacheWays": 1, "dCacheWriteback": True,
        "loadQueueEntries": 2, "l2CacheBytes": 0, "pmpEntries": 0,
        "floatingPointBits": 64, "enableVector": True,
        "vectorVlen": 512, "vectorDlen": 512, "vectorMemBits": 512, "axiDataBits": 512,
        "memoryRegions": cacheable_ram,
    }
    dcache_rtl, gen_times["DataCache"] = build_unit(cfg_dcache, "DitDahA1DataCache", out_root / "dcache")

    # 2. ReadQueue with multi-beat cache-line refills and 2 slots on data port
    cfg_rq = {
        "hartCount": 1, "virtualAddressBits": 0, "iCacheBytes": 0,
        "dCacheBytes": 8192, "dCacheRefillBytes": 64, "loadQueueEntries": 2,
        "fabricReadSlots": 2, "l2CacheBytes": 0, "pmpEntries": 0, "axiDataBits": 256,
        "memoryRegions": cacheable_ram,
    }
    rq_rtl, gen_times["ReadQueue"] = build_unit(cfg_rq, "DitDahA1ReadQueue", out_root / "rq")

    # 3. Translation with Sv39 + Hypervisor two-stage walk
    cfg_trans = {
        "hartCount": 1, "virtualAddressBits": 39, "iCacheBytes": 0, "dCacheBytes": 0,
        "l2CacheBytes": 0, "pmpEntries": 0,
        "enableUserMode": True, "enableSupervisorMode": True,
        "enableHypervisorMode": True, "enableInterrupts": True,
    }
    trans_rtl, gen_times["Translation"] = build_unit(cfg_trans, "DitDahA1Translation", out_root / "trans")

    # 4. Backend with dual-issue + concurrent LSU + JTAG debug
    cfg_backend = {
        "hartCount": 1, "virtualAddressBits": 0, "iCacheBytes": 0, "dCacheBytes": 0,
        "l2CacheBytes": 0, "pmpEntries": 0,
        "issueWidth": 2, "loadQueueEntries": 2, "enableM": False, "enableA": False,
        "enableJtag": True, "debugBase": "65536", "jtagIdcode": 1,
    }
    backend_rtl, gen_times["Backend"] = build_unit(cfg_backend, "DitDahA1Backend", out_root / "backend")

    # Negative-control mutations (each re-introduces a fixed bug and must fail with rc==2)
    dcache_sv = dcache_rtl / "DitDahA1DataCache.sv"
    dcache_mut = _mutate_first(
        dcache_sv,
        r"(wire\s+earlyLoad_respValid_0\s*=\s*earlyPending & ~\(invalidating & (?:probeRequest_address\[12:6\]|invalidateIndex_layerCapture) == earlyLineIdx\)\s*)& _GEN_\d+_layerCapture (& hit;)",
        r"\g<1>\g<2>",
    )
    rq_sv = rq_rtl / "DitDahA1ReadQueue.sv"
    rq_mut = _mutate_first(
        rq_sv,
        r"held <= ~responseLock & \(responseLock_0 \| held\);",
        "held <= 1'h0;",
    )
    trans_sv = trans_rtl / "DitDahA1Translation.sv"
    trans_mut = _mutate_first(
        trans_sv,
        r"complete & guestMxr",
        "guestMxr",
    )
    backend_sv = backend_rtl / "DitDahA1Backend.sv"
    backend_mut_lane1 = _mutate_first(
        backend_sv,
        r"(memoryLane1Mem_layerCapture & memoryLane1Mem_layerCapture_0);",
        r"\g<1> & ~memoryPackets_1_instruction_fault;",
    )
    backend_mut_dbg = _mutate_first(
        backend_sv,
        r"debugBreakPending \? 3'h1 : debug_haltReq \? 3'h3 : 3'h4;",
        "debug_haltReq ? 3'h3 : debugBreakPending ? 3'h1 : 3'h4;",
    )

    tasks = [
        # Positive proofs and non-vacuous covers
        dict(work_dir=out_root / "sby", rtl_dir=dcache_rtl, top="DitDahA1DataCache",
             tag="dcache_bmc", mode="bmc", depth=8, expect_pass=True),
        dict(work_dir=out_root / "sby", rtl_dir=dcache_rtl, top="DitDahA1DataCache",
             tag="dcache_cover", mode="cover", depth=14, include_safety=False, include_cover=True, expect_pass=True),
        dict(work_dir=out_root / "sby", rtl_dir=rq_rtl, top="DitDahA1ReadQueue",
             tag="rq_bmc", mode="bmc", depth=12, expect_pass=True),
        dict(work_dir=out_root / "sby", rtl_dir=rq_rtl, top="DitDahA1ReadQueue",
             tag="rq_cover", mode="cover", depth=14, include_safety=False, include_cover=True, expect_pass=True),
        dict(work_dir=out_root / "sby", rtl_dir=trans_rtl, top="DitDahA1Translation",
             tag="trans_prove", mode="prove", depth=10, expect_pass=True),
        dict(work_dir=out_root / "sby", rtl_dir=trans_rtl, top="DitDahA1Translation",
             tag="trans_cover", mode="cover", depth=10, include_safety=False, include_cover=True, expect_pass=True),
        dict(work_dir=out_root / "sby", rtl_dir=backend_rtl, top="DitDahA1Backend",
             tag="backend_prove", mode="prove", depth=4, top_only=True, expect_pass=True),
        dict(work_dir=out_root / "sby", rtl_dir=backend_rtl, top="DitDahA1Backend",
             tag="backend_cover", mode="cover", depth=30, top_only=True, include_safety=False, include_cover=True, expect_pass=True),
        # Negative controls (must fail with counterexample)
        dict(work_dir=out_root / "sby", rtl_dir=dcache_rtl, top="DitDahA1DataCache",
             tag="dcache_neg_drop_set", mode="bmc", depth=8,
             mutated_files={"DitDahA1DataCache.sv": dcache_mut}, expect_pass=False),
        dict(work_dir=out_root / "sby", rtl_dir=rq_rtl, top="DitDahA1ReadQueue",
             tag="rq_neg_frame_unlock", mode="bmc", depth=12,
             mutated_files={"DitDahA1ReadQueue.sv": rq_mut}, expect_pass=False),
        dict(work_dir=out_root / "sby", rtl_dir=trans_rtl, top="DitDahA1Translation",
             tag="trans_neg_implicit_mxr", mode="bmc", depth=8,
             mutated_files={"DitDahA1Translation.sv": trans_mut}, expect_pass=False),
        dict(work_dir=out_root / "sby", rtl_dir=backend_rtl, top="DitDahA1Backend",
             tag="backend_neg_lane1_fault", mode="bmc", depth=10, top_only=True,
             mutated_files={"DitDahA1Backend.sv": backend_mut_lane1}, expect_pass=False),
        dict(work_dir=out_root / "sby", rtl_dir=backend_rtl, top="DitDahA1Backend",
             tag="backend_neg_debug_cause", mode="bmc", depth=30, top_only=True,
             mutated_files={"DitDahA1Backend.sv": backend_mut_dbg}, expect_pass=False),
    ]

    results = run_slang_sby_parallel(tasks, max_workers=args.jobs)
    report = {
        "totalSeconds": round(monotonic() - t_total, 3),
        "rtlGenSeconds": gen_times,
        "tasks": results,
    }
    (out_root / "core_formal_layers.json").write_text(json.dumps(report, indent=2) + "\n")

    print("\n=== Core / Cache / ReadQueue / Translation Formal Summary (ranked by uncached solver time) ===")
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
