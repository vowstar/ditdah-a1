#!/usr/bin/env python3
# SPDX-FileCopyrightText: 2026 Huang Rui <vowstar@gmail.com>
# SPDX-License-Identifier: MIT
"""Formal-layer SBY proofs for RVC cross-page fetch and wide frontend invariants."""

from __future__ import annotations

import argparse
import json
from pathlib import Path
import subprocess
import sys
from time import monotonic

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "test"))
from formal_slang import formal_jobs, run_slang_sby_parallel  # noqa: E402


CACHEABLE_RAM = [
    {
        "base": "0",
        "size": "1048576",
        "readable": True,
        "writable": True,
        "executable": True,
        "atomic": True,
        "device": False,
        "dataCacheable": True,
    }
]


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


def make_fetch_fastc_config() -> dict:
    return {
        "hartCount": 1,
        "issueWidth": 1,
        "virtualAddressBits": 39,
        "iCacheBytes": 8192,
        "dCacheBytes": 0,
        "l2CacheBytes": 0,
        "pmpEntries": 0,
        "enableC": True,
        "enableUserMode": True,
        "enableSupervisorMode": True,
        "enableHypervisorMode": True,
        "enableSvpbmt": True,
        "enableInterrupts": True,
        "enableBranchPrediction": False,
        "memoryRegions": CACHEABLE_RAM,
    }


def make_frontend_widec_config() -> dict:
    return {
        "hartCount": 1,
        "issueWidth": 3,
        "virtualAddressBits": 39,
        "iCacheBytes": 8192,
        "dCacheBytes": 0,
        "l2CacheBytes": 0,
        "axiDataBits": 128,
        "enableBurstRefill": True,
        "pmpEntries": 0,
        "enableC": True,
        "enableUserMode": True,
        "enableSupervisorMode": True,
        "enableHypervisorMode": True,
        "enableSvpbmt": True,
        "enableInterrupts": True,
        "enableBranchPrediction": True,
        "branchPredictorEntries": 64,
        "memoryRegions": CACHEABLE_RAM,
    }


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output", type=Path, default=Path("result/rvc-cross-page-formal"))
    parser.add_argument("--jobs", type=int, default=formal_jobs(2))
    parser.add_argument("--only", choices=("all", "fetch", "frontend"), default="all")
    parser.add_argument("--prove-frontend", action="store_true", help="Also run k-induction prove on DitDahA1Frontend")
    parser.add_argument("--bmc-depth", type=int, default=12)
    args = parser.parse_args()

    out_root = args.output.resolve()
    out_root.mkdir(parents=True, exist_ok=True)
    t_total = monotonic()
    gen_times: dict[str, float] = {}
    tasks: list[dict] = []

    if args.only in ("all", "fetch"):
        fetch_rtl, gen_times["FetchFastC"] = build_unit(
            make_fetch_fastc_config(), "DitDahA1Fetch", out_root / "fetch_fastc"
        )
        tasks.extend([
            dict(
                work_dir=out_root / "sby",
                rtl_dir=fetch_rtl,
                top="DitDahA1Fetch",
                tag="fetch_fastc_prove",
                mode="prove",
                depth=4,
                top_only=True,
                expect_pass=True,
            ),
            dict(
                work_dir=out_root / "sby",
                rtl_dir=fetch_rtl,
                top="DitDahA1Fetch",
                tag="fetch_fastc_cover",
                mode="cover",
                depth=20,
                top_only=True,
                include_safety=False,
                include_cover=True,
                expect_pass=True,
            ),
        ])

    if args.only in ("all", "frontend"):
        fe_rtl, gen_times["FrontendWideC"] = build_unit(
            make_frontend_widec_config(), "DitDahA1Frontend", out_root / "frontend_widec"
        )
        tasks.extend([
            dict(
                work_dir=out_root / "sby",
                rtl_dir=fe_rtl,
                top="DitDahA1Frontend",
                tag="frontend_widec_bmc",
                mode="bmc",
                depth=args.bmc_depth,
                expect_pass=True,
            ),
            dict(
                work_dir=out_root / "sby",
                rtl_dir=fe_rtl,
                top="DitDahA1Frontend",
                tag="frontend_widec_cover",
                mode="cover",
                depth=22,
                include_safety=False,
                include_cover=True,
                expect_pass=True,
            ),
        ])
        if args.prove_frontend:
            tasks.append(
                dict(
                    work_dir=out_root / "sby",
                    rtl_dir=fe_rtl,
                    top="DitDahA1Frontend",
                    tag="frontend_widec_prove",
                    mode="prove",
                    depth=6,
                    expect_pass=True,
                )
            )

    results = run_slang_sby_parallel(tasks, max_workers=args.jobs)
    report = {
        "totalSeconds": round(monotonic() - t_total, 3),
        "rtlGenSeconds": gen_times,
        "tasks": results,
    }
    (out_root / "rvc_cross_page_formal.json").write_text(json.dumps(report, indent=2) + "\n")

    print("\n=== RVC Cross-Page Formal Summary ===")
    for item in results:
        print(
            f"  {item['tag']:26s} mode={item['mode']:5s} depth={item['depth']:2d} "
            f"cache={item.get('cache', '?'):4s} wall={item.get('seconds', 0.0):5.2f}s status={item['status']}"
        )
    print(f"Total elapsed: {report['totalSeconds']:.2f}s ({len(results)} tasks)")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
