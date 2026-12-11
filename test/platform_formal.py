#!/usr/bin/env python3
# SPDX-FileCopyrightText: 2026 Huang Rui <vowstar@gmail.com>
# SPDX-License-Identifier: MIT
"""Formal-layer proofs, negative controls, and FPGA memory-replacement checks for platform interrupts."""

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
from cluster import base_cluster_config
from formal_slang import run_slang_sby_parallel


def build_unit(cfg: dict, top: str, out_dir: Path) -> tuple[Path, float]:
    t0 = monotonic()
    out_dir.mkdir(parents=True, exist_ok=True)
    cfg_path = out_dir / "config.json"
    cfg_path.write_text(json.dumps(cfg, indent=2) + "\n")
    rtl_dir = out_dir / "rtl"
    subprocess.run(
        [
            "build-ditdah-a1",
            "--config", str(cfg_path),
            "--top", top,
            "--no-trace",
            "--formal-layers",
            "--output", str(rtl_dir),
        ],
        check=True,
        stdout=subprocess.DEVNULL,
    )
    return rtl_dir, round(monotonic() - t0, 3)


def _mutate_first(sv_path: Path, pattern: str, replacement: str) -> str:
    text = sv_path.read_text()
    new_text, count = re.subn(pattern, replacement, text, count=1)
    assert count == 1, f"Negative-control regex {pattern!r} matched {count} times in {sv_path.name}"
    return new_text


def verify_fpga_memory_replacement(out_root: Path) -> dict:
    t0 = monotonic()
    cfg = base_cluster_config(harts=4, l2_bytes=131072, vector=True)
    cfg.update(
        enableUserMode=True,
        enableSupervisorMode=True,
        enableInterrupts=True,
        enableCounters=True,
        enableSupervisorExternalInterrupt=True,
        enableAclintSswi=True,
        asyncTimeTick=True,
        enableExternalResetVector=True,
        enableHartStatusPins=True,
        enableCoherentDmaPort=True,
        enableSplitMmioAxi=True,
        axiDataBits=256,
        axiMemPorts=2,
    )
    src_dir = out_root / "fpga_mem_src"
    dst_dir = out_root / "fpga_mem_dst"
    src_dir.mkdir(parents=True, exist_ok=True)
    cfg_path = src_dir / "config.json"
    cfg_path.write_text(json.dumps(cfg, indent=2) + "\n")
    rtl_dir = src_dir / "rtl"
    subprocess.run(
        ["python3", str(ROOT / "scripts/build_rtl.py"), "--config", str(cfg_path), "--no-trace", "--output", str(rtl_dir)],
        check=True,
        stdout=subprocess.DEVNULL,
    )
    subprocess.run(
        ["python3", str(ROOT / "scripts/replace_memories_fpga.py"), "--input", str(rtl_dir), "--output", str(dst_dir)],
        check=True,
        stdout=subprocess.DEVNULL,
    )
    manifest = json.loads((dst_dir / "fpga_memory_manifest.json").read_text())
    assert manifest["replacedCount"] >= 9, f"Expected >= 9 StorageArray replacements, got {manifest}"
    styles = {item["style"] for item in manifest["replaced"]}
    assert {"block", "distributed"}.issubset(styles), f"Expected block and distributed entries in {manifest}"
    for sv in dst_dir.glob("*.sv"):
        txt = sv.read_text()
        assert not re.search(r"Memory\[_(?:R0_addr|RW0_raddr)_d0\]\s*:\s*[0-9]+'bx;", txt), f"Residual X-read in {sv.name}"
    return {
        "replacedCount": manifest["replacedCount"],
        "totalFiles": manifest["totalFiles"],
        "styles": sorted(styles),
        "seconds": round(monotonic() - t0, 3),
    }


def main() -> int:
    ap = argparse.ArgumentParser(description="Formal-layer verification for PLIC/ACLINT/CSR SEIP and FPGA memory replacement")
    ap.add_argument("--output", default=str(ROOT / "result" / "platform-formal"))
    ap.add_argument("--jobs", type=int, default=4)
    args = ap.parse_args()

    out_root = Path(args.output)
    out_root.mkdir(parents=True, exist_ok=True)
    t_total = monotonic()
    gen_times: dict[str, float] = {}

    base_regions = [
        {"base": "0", "size": "16777216", "readable": True, "writable": True,
         "executable": True, "atomic": True, "device": False, "dataCacheable": True},
        {"base": "33554432", "size": "65536", "readable": True, "writable": True,
         "executable": False, "atomic": False, "device": True, "dataCacheable": False},
    ]

    # 1. DitDahA1Plic (2 harts x M+S = 4 contexts, 6 sources, 3-bit priority)
    cfg_plic = {
        "hartCount": 2,
        "enableInterrupts": True,
        "enableUserMode": True,
        "enableSupervisorMode": True,
        "plicSources": 6,
        "plicPriorityBits": 3,
        "memoryRegions": base_regions,
    }
    plic_rtl, gen_times["Plic"] = build_unit(cfg_plic, "DitDahA1Plic", out_root / "plic")

    # 2. DitDahA1LocalInterrupts (ACLINT: MTIMER + asyncTimeTick + MSWI + SSWI)
    cfg_aclint = {
        "hartCount": 2,
        "enableInterrupts": True,
        "enableUserMode": True,
        "enableSupervisorMode": True,
        "enableCounters": True,
        "localInterruptBase": "33554432",
        "enableAclintSswi": True,
        "asyncTimeTick": True,
        "memoryRegions": base_regions,
    }
    aclint_rtl, gen_times["Aclint"] = build_unit(cfg_aclint, "DitDahA1LocalInterrupts", out_root / "aclint")

    # 3. DitDahA1Csr (SEIP hardware pin + RMW hiding + ACLINT SSWI + Sv48 hgatp)
    cfg_csr = {
        "hartCount": 1,
        "enableInterrupts": True,
        "enableUserMode": True,
        "enableSupervisorMode": True,
        "enableHypervisorMode": True,
        "virtualAddressBits": 48,
        "enableCounters": True,
        "enableSstc": True,
        "localInterruptBase": "33554432",
        "enableSupervisorExternalInterrupt": True,
        "enableAclintSswi": True,
        "memoryRegions": base_regions,
    }
    csr_rtl, gen_times["CsrSeip"] = build_unit(cfg_csr, "DitDahA1Csr", out_root / "csr")

    # Negative-control mutations
    plic_sv = plic_rtl / "DitDahA1Plic.sv"
    plic_mut = _mutate_first(
        plic_sv,
        r"assign notify_1_layerCapture = bestPrio_1_layerCapture > thresholds_0;",
        "assign notify_1_layerCapture = bestPrio_1_layerCapture >= thresholds_0;",
    )
    aclint_sv = aclint_rtl / "DitDahA1LocalInterrupts.sv"
    aclint_mut = _mutate_first(
        aclint_sv,
        r"wire\s+setSupervisorSoftware_0_0\s*=\s*write & sswiAccess & memory_request_bits_data\[0\];",
        "wire setSupervisorSoftware_0_0 = 1'h0;",
    )
    csr_sv = csr_rtl / "DitDahA1Csr.sv"
    csr_mut = _mutate_first(
        csr_sv,
        r"pending_layerCapture\[13:10\],\s+supExt_layerCapture,\s+pending_layerCapture\[8:0\]",
        "pending_layerCapture[13:10], pending_layerCapture[9], pending_layerCapture[8:0]",
    )

    tasks = [
        dict(work_dir=out_root / "sby", rtl_dir=plic_rtl, top="DitDahA1Plic",
             tag="plic_prove", mode="prove", depth=10, expect_pass=True),
        dict(work_dir=out_root / "sby", rtl_dir=plic_rtl, top="DitDahA1Plic",
             tag="plic_cover", mode="cover", depth=12, include_safety=False, include_cover=True, expect_pass=True),
        dict(work_dir=out_root / "sby", rtl_dir=plic_rtl, top="DitDahA1Plic",
             tag="plic_neg_thresh", mode="bmc", depth=8, mutated_files={"DitDahA1Plic.sv": plic_mut}, expect_pass=False),
        dict(work_dir=out_root / "sby", rtl_dir=aclint_rtl, top="DitDahA1LocalInterrupts",
             tag="aclint_prove", mode="prove", depth=10, expect_pass=True),
        dict(work_dir=out_root / "sby", rtl_dir=aclint_rtl, top="DitDahA1LocalInterrupts",
             tag="aclint_cover", mode="cover", depth=12, include_safety=False, include_cover=True, expect_pass=True),
        dict(work_dir=out_root / "sby", rtl_dir=aclint_rtl, top="DitDahA1LocalInterrupts",
             tag="aclint_neg_sswi", mode="bmc", depth=6, mutated_files={"DitDahA1LocalInterrupts.sv": aclint_mut}, expect_pass=False),
        dict(work_dir=out_root / "sby", rtl_dir=csr_rtl, top="DitDahA1Csr",
             tag="csr_seip_prove", mode="prove", depth=10, expect_pass=True),
        dict(work_dir=out_root / "sby", rtl_dir=csr_rtl, top="DitDahA1Csr",
             tag="csr_seip_neg_rmw", mode="bmc", depth=6, mutated_files={"DitDahA1Csr.sv": csr_mut}, expect_pass=False),
    ]

    results = run_slang_sby_parallel(tasks, max_workers=args.jobs)
    fpga_mem = verify_fpga_memory_replacement(out_root)
    report = {
        "totalSeconds": round(monotonic() - t_total, 3),
        "rtlGenSeconds": gen_times,
        "fpgaMemoryReplacement": fpga_mem,
        "tasks": results,
    }
    (out_root / "platform_formal.json").write_text(json.dumps(report, indent=2) + "\n")

    print("\n=== Platform Interrupt Formal & FPGA Memory-Replacement Summary ===")
    for item in sorted(results, key=lambda r: r.get("uncachedSeconds", 0.0), reverse=True):
        print(
            f"  {item['tag']:26s} mode={item['mode']:5s} depth={item['depth']:2d} "
            f"cache={item.get('cache','?'):4s} uncached={item.get('uncachedSeconds',0.0):6.2f}s "
            f"wall={item.get('seconds',0.0):5.2f}s status={item['status']}"
        )
    print(f"  FPGA StorageArray replacement: {fpga_mem}")
    print(f"Total elapsed: {report['totalSeconds']:.2f}s  ({len(results)} tasks)")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
