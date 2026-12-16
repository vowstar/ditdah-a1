#!/usr/bin/env python3
# SPDX-FileCopyrightText: 2026 Huang Rui <vowstar@gmail.com>
# SPDX-License-Identifier: MIT
"""Open-source yosys-slang + SBY Formal-layer proofs and negative controls for
scalar core, CSR/MulDiv/BitManip, debug transport, AXI/fabric/bridge, and
external CHI-E/AXI5 Syntheke units.
"""

from __future__ import annotations

import argparse
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
from time import monotonic

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "test"))
sys.path.insert(0, str(ROOT / "formal" / "chi_rnf"))
from cluster import base_cluster_config
from formal_slang import formal_jobs, run_slang_sby_parallel
from chi_rnf_sby import DEFAULT_RNF_PARAM, elaborate_chi_rnf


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


def build_syntheke_units(out_root: Path) -> tuple[dict[str, Path], float]:
    """Elaborate DitDahA1ChiExtSyntheke AXI5/SN-F units with Formal layers."""
    t0 = monotonic()
    env = dict(os.environ)
    env["DITDAH_A1_SOURCE"] = str(ROOT / "ditdah_a1/src")
    env["DITDAH_A1_GENERATOR"] = "DitDahA1ChiExtAxi5Main"
    axi5_dir = out_root / "syntheke_axi5"
    snf_dir = out_root / "syntheke_snf"
    for mode, dst in (("axi5-protocol", axi5_dir), ("ext-snf", snf_dir)):
        shutil.rmtree(dst, ignore_errors=True)
        dst.mkdir(parents=True, exist_ok=True)
        subprocess.run(
            ["elaborate-ditdah-a1", "--mode", mode, "--output", str(dst), "--elaborate", "--formal-layers"],
            check=True,
            cwd=ROOT,
            env=env,
            stdout=subprocess.DEVNULL,
        )
    specs = [
        ("DitDahA1Axi5MasterStub", axi5_dir / "mlirbc/DitDahA1Axi5Harness", ["DitDahA1Axi5MasterStub.mlirbc"]),
        ("DitDahA1Axi5SlaveStub", axi5_dir / "mlirbc/DitDahA1Axi5Harness", ["DitDahA1Axi5SlaveStub.mlirbc"]),
        (
            "DitDahA1ChiSnfAxi5Port",
            snf_dir / "mlirbc/DitDahA1ChiExtSnfSystem",
            ["DitDahA1ChiSnfAxi5Port.mlirbc", "DitDahA1ChiSnfAxiBridge.mlirbc"],
        ),
    ]
    rtl_dirs: dict[str, Path] = {}
    for top, mlir_dir, inputs in specs:
        unit_dir = out_root / top
        rtl = unit_dir / "rtl"
        shutil.rmtree(rtl, ignore_errors=True)
        rtl.mkdir(parents=True, exist_ok=True)
        linked = unit_dir / "linked.mlirbc"
        subprocess.run(
            ["firld", *inputs, "--base-circuit", top, "-o", str(linked)],
            check=True,
            cwd=mlir_dir,
            stdout=subprocess.DEVNULL,
        )
        subprocess.run(
            [
                "firtool", str(linked), "--split-verilog", "-o", str(rtl),
                "--default-layer-specialization=disable",
                "--disable-all-randomization",
                "--strip-debug-info",
            ],
            check=True,
            cwd=ROOT,
            stdout=subprocess.DEVNULL,
        )
        fdir = rtl / "formal"
        fdir.mkdir(exist_ok=True)
        for sv in dict.fromkeys(list(rtl.glob("*Formal*.sv")) + list(rtl.glob("layers-*.sv"))):
            sv.rename(fdir / sv.name)
        (rtl / "filelist.f").write_text("\n".join(sorted(p.name for p in rtl.glob("*.sv"))) + "\n")
        fsv = sorted(p.name for p in fdir.glob("*.sv"))
        (fdir / "filelist.f").write_text("\n".join(fsv) + "\n")
        for kind, key in (("safety.f", "Safety"), ("assume.f", "Assume"), ("cover.f", "Cover")):
            items = [n for n in fsv if f"Formal_{key}" in n or f"Formal-{key}" in n]
            (fdir / kind).write_text("\n".join(items) + ("\n" if items else ""))
        rtl_dirs[top] = rtl
    return rtl_dirs, round(monotonic() - t0, 3)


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

    # 5. CSR with Sstc + Hypervisor (stimeExpiredReg / vstimeExpiredReg / henvcfg.STCE)
    cfg_csr_sstc = {
        "hartCount": 1, "virtualAddressBits": 39, "iCacheBytes": 0, "dCacheBytes": 0,
        "l2CacheBytes": 0, "pmpEntries": 16,
        "enableUserMode": True, "enableSupervisorMode": True, "enableHypervisorMode": True,
        "enableInterrupts": True, "enableCounters": True, "enableSstc": True,
        "memoryRegions": cacheable_ram,
    }
    csr_rtl, gen_times["CsrSstc"] = build_unit(cfg_csr_sstc, "DitDahA1Csr", out_root / "csr_sstc")

    # 6. MulDiv (Booth + Wallace + 128-bit CPA + iterative divider)
    cfg_muldiv = {
        "hartCount": 1, "virtualAddressBits": 0, "iCacheBytes": 0, "dCacheBytes": 0,
        "l2CacheBytes": 0, "pmpEntries": 0, "enableM": True, "enableC": True,
        "memoryRegions": cacheable_ram,
    }
    muldiv_rtl, gen_times["MulDiv"] = build_unit(cfg_muldiv, "DitDahA1MulDiv", out_root / "muldiv")

    # 7. BitManipUnit (Zba/Zbb/Zbc/Zbs/Zicond)
    cfg_bm = {
        "hartCount": 1, "virtualAddressBits": 0, "iCacheBytes": 0, "dCacheBytes": 0,
        "l2CacheBytes": 0, "pmpEntries": 0,
        "enableZba": True, "enableZbb": True, "enableZbc": True, "enableZbs": True, "enableZicond": True,
        "memoryRegions": cacheable_ram,
    }
    bm_rtl, gen_times["BitManipUnit"] = build_unit(cfg_bm, "DitDahA1BitManipUnit", out_root / "bitmanip")

    # 8-9. JTAG DTM + DMI CDC Bridge
    cfg_dbg = {
        "hartCount": 1, "virtualAddressBits": 0, "iCacheBytes": 0, "dCacheBytes": 0,
        "l2CacheBytes": 0, "pmpEntries": 0,
        "enableJtag": True, "debugBase": "67108864", "jtagIdcode": 0xA126AFFF,
        "memoryRegions": cacheable_ram,
    }
    jtag_rtl, gen_times["JtagDtm"] = build_unit(cfg_dbg, "DitDahA1JtagDtm", out_root / "jtag_dtm")
    dmi_rtl, gen_times["DmiBridge"] = build_unit(cfg_dbg, "DitDahA1DmiBridge", out_root / "dmi_bridge")

    # 10-11. AXI4 Master Adapter + Memory Fabric
    cfg_axi = {
        "hartCount": 1, "virtualAddressBits": 0, "iCacheBytes": 0, "dCacheBytes": 0,
        "l2CacheBytes": 0, "pmpEntries": 0, "axiDataBits": 64, "enableBurstRefill": True,
        "memoryRegions": cacheable_ram,
    }
    axi_rtl, gen_times["Axi"] = build_unit(cfg_axi, "DitDahA1Axi", out_root / "axi")
    cfg_fab = {
        "hartCount": 1, "virtualAddressBits": 0, "iCacheBytes": 0, "dCacheBytes": 0,
        "l2CacheBytes": 0, "pmpEntries": 0, "axiDataBits": 64, "fabricReadSlots": 2,
        "enableBurstRefill": True, "enableSplitMmioAxi": True,
        "memoryRegions": cacheable_ram + [
            {"base": "268435456", "size": "65536", "readable": True, "writable": True,
             "executable": False, "atomic": False, "device": True, "dataCacheable": False},
        ],
    }
    fab_rtl, gen_times["MemoryFabric"] = build_unit(cfg_fab, "DitDahA1MemoryFabric", out_root / "fabric")

    # 12. CoherentLinkAxiBridge (earlyWrIsCopyBack + WSTRB alignment invariants)
    cfg_axibr = base_cluster_config(harts=4, l2_bytes=131072, vector=False)
    cfg_axibr.update(coherentDataBits=128, axiDataBits=64, enableJtag=True, jtagIdcode=0xA126AFFF, debugBase="67108864")
    axibr_rtl, gen_times["CoherentLinkAxiBridge"] = build_unit(cfg_axibr, "DitDahA1CoherentLinkAxiBridge", out_root / "axi_bridge")

    # 13-15. ChiExtSyntheke (Axi5MasterStub, Axi5SlaveStub, ChiSnfAxi5Port)
    syntheke_rtls, gen_times["ChiExtSyntheke"] = build_syntheke_units(out_root)
    axi5_mstub_rtl = syntheke_rtls["DitDahA1Axi5MasterStub"]
    axi5_sstub_rtl = syntheke_rtls["DitDahA1Axi5SlaveStub"]
    chi_snf_port_rtl = syntheke_rtls["DitDahA1ChiSnfAxi5Port"]

    # 16. PowerCtrl with CHI-E SYSCOREQ/SYSCOACK 4-phase Q-Channel sequencing
    cfg_pwr_sysco = base_cluster_config(harts=1, l2_bytes=131072, vector=False)
    cfg_pwr_sysco.update(
        chiInterconnect=True, coherentDataBits=256, axiMemPorts=1,
        enablePowerControl=True, enableChiSysco=True,
    )
    pwr_sysco_rtl, gen_times["PowerCtrlSysco"] = build_unit(cfg_pwr_sysco, "DitDahA1PowerCtrl", out_root / "power_ctrl_sysco")

    # 17. CHI-E RN-F with SYSCOREQ/SYSCOACK 4-phase snoop preservation
    t0_rnf = monotonic()
    rnf_sysco_param = json.loads(json.dumps(DEFAULT_RNF_PARAM))
    rnf_sysco_param["chi"]["enableSysco"] = True
    rnf_sysco_rtl = elaborate_chi_rnf(out_root / "chi_rnf_sysco", param_dict=rnf_sysco_param, formal_layers=True)
    gen_times["ChiRnfSysco"] = round(monotonic() - t0_rnf, 3)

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
    csr_mut = _mutate_first(
        csr_rtl / "DitDahA1Csr.sv",
        r"stimeExpiredReg <= (ge64Prefix\w*) & ~\(write & [^;]+\);",
        r"stimeExpiredReg <= \g<1>;",
    )
    muldiv_mut = _mutate_first(
        muldiv_rtl / "DitDahA1MulDiv.sv",
        r"mulSum\[127:64\] \+ mulCarry\[127:64\] \+ 64'h1",
        "mulSum[127:64] + mulCarry[127:64]",
    )
    bm_mut = _mutate_first(
        bm_rtl / "DitDahA1BitManipUnit.sv",
        r"wire\s+isSlowBm_layerCapture\s*=\s*[^;]+;",
        "wire        isSlowBm_layerCapture = 1'h0;",
    )
    jtag_mut = _mutate_first(
        jtag_rtl / "DitDahA1JtagDtm.sv",
        r"sticky <= 2'h3;",
        "sticky <= 2'h1;",
    )
    dmi_mut = _mutate_first(
        dmi_rtl / "DitDahA1DmiBridge.sv",
        r"wire\s+downstream_response_ready_0\s*=\s*_GEN_\d+_layerCapture;",
        "wire        downstream_response_ready_0 = 1'h1;",
    )
    axi_mut = _mutate_first(
        axi_rtl / "DitDahA1Axi.sv",
        r"wire\s+axi_aw_valid_0\s*=\s*issuing & request_write & ~awDone;",
        "wire         axi_aw_valid_0 = issuing & ~awDone;",
    )
    fab_mut = _mutate_first(
        fab_rtl / "DitDahA1MemoryFabric.sv",
        r"wire\s+axi_ar_valid_0\s*=\s*_GEN_\d+_layerCapture;",
        "wire        axi_ar_valid_0 = 1'h1;",
    )
    axibr_mut = _mutate_first(
        axibr_rtl / "DitDahA1CoherentLinkAxiBridge.sv",
        r"wire \[7:0\]\s+axi_w_bits_strb_0 = wIsLine \? 8'hFF : _GEN_\d+\[7:0\];",
        "wire [7:0]       axi_w_bits_strb_0 = 8'hFF;",
    )
    axi5_mstub_mut = _mutate_first(
        axi5_mstub_rtl / "DitDahA1Axi5MasterStub.sv",
        r"wire\s+status_tick_0\s*=\s*[^;]+;",
        "wire status_tick_0 = 1'h0;",
    )
    axi5_sstub_mut = _mutate_first(
        axi5_sstub_rtl / "DitDahA1Axi5SlaveStub.sv",
        r"wire\s+status_tick_0\s*=\s*[^;]+;",
        "wire status_tick_0 = 1'h0;",
    )
    chi_snf_port_mut = _mutate_first(
        chi_snf_port_rtl / "DitDahA1ChiSnfAxi5Port.sv",
        r"\.axi5_awakeup\s*\(axi5_awakeup_0\),",
        ".axi5_awakeup        (/* mutated */),",
    ).replace(
        "assign axi5_awakeup = axi5_awakeup_0;",
        "assign axi5_awakeup_0 = 1'h0;\n  assign axi5_awakeup = axi5_awakeup_0;",
    )
    pwr_sysco_mut = _mutate_first(
        pwr_sysco_rtl / "DitDahA1PowerCtrl.sv",
        r"assign syscoReq = (_GEN_\d+_layerCapture) & state != 3'h5;",
        r"assign syscoReq = \1 & state != 3'h3;",
    )
    rnf_sysco_mut = _mutate_first(
        rnf_sysco_rtl / "DitDahA1ChiRnf.sv",
        r"reqFall_layerCapture & ackFall_layerCapture & syscoReqIn",
        "reqFall_layerCapture & syscoReqIn",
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
        # CSR Sstc+H, MulDiv, BitManipUnit
        dict(work_dir=out_root / "sby", rtl_dir=csr_rtl, top="DitDahA1Csr",
             tag="csr_sstc_prove", mode="prove", depth=4, expect_pass=True),
        dict(work_dir=out_root / "sby", rtl_dir=csr_rtl, top="DitDahA1Csr",
             tag="csr_sstc_cover", mode="cover", depth=8, include_safety=False, include_cover=True, expect_pass=True),
        dict(work_dir=out_root / "sby", rtl_dir=csr_rtl, top="DitDahA1Csr",
             tag="csr_sstc_neg_stime_clear", mode="bmc", depth=4,
             mutated_files={"DitDahA1Csr.sv": csr_mut}, expect_pass=False),
        dict(work_dir=out_root / "sby", rtl_dir=muldiv_rtl, top="DitDahA1MulDiv",
             tag="muldiv_prove", mode="prove", depth=2, expect_pass=True),
        dict(work_dir=out_root / "sby", rtl_dir=muldiv_rtl, top="DitDahA1MulDiv",
             tag="muldiv_cover", mode="cover", depth=38, include_safety=False, include_cover=True, expect_pass=True),
        dict(work_dir=out_root / "sby", rtl_dir=muldiv_rtl, top="DitDahA1MulDiv",
             tag="muldiv_neg_cpa", mode="bmc", depth=4,
             mutated_files={"DitDahA1MulDiv.sv": muldiv_mut}, expect_pass=False),
        dict(work_dir=out_root / "sby", rtl_dir=bm_rtl, top="DitDahA1BitManipUnit",
             tag="bitmanip_prove", mode="prove", depth=2, expect_pass=True),
        dict(work_dir=out_root / "sby", rtl_dir=bm_rtl, top="DitDahA1BitManipUnit",
             tag="bitmanip_cover", mode="cover", depth=4, include_safety=False, include_cover=True, expect_pass=True),
        dict(work_dir=out_root / "sby", rtl_dir=bm_rtl, top="DitDahA1BitManipUnit",
             tag="bitmanip_neg_slow_bm", mode="bmc", depth=4,
             mutated_files={"DitDahA1BitManipUnit.sv": bm_mut}, expect_pass=False),
        # JTAG DTM, DMI Bridge, AXI, MemoryFabric, CoherentLinkAxiBridge
        dict(work_dir=out_root / "sby", rtl_dir=jtag_rtl, top="DitDahA1JtagDtm",
             tag="jtag_dtm_prove", mode="prove", depth=10, engine="abc pdr",
             clock_signal="tck", multiclock=True, expect_pass=True),
        dict(work_dir=out_root / "sby", rtl_dir=jtag_rtl, top="DitDahA1JtagDtm",
             tag="jtag_dtm_cover", mode="cover", depth=130,
             clock_signal="tck", multiclock=True, include_safety=False, include_cover=True, expect_pass=True),
        dict(work_dir=out_root / "sby", rtl_dir=jtag_rtl, top="DitDahA1JtagDtm",
             tag="jtag_dtm_neg_sticky", mode="bmc", depth=130,
             clock_signal="tck", multiclock=True,
             mutated_files={"DitDahA1JtagDtm.sv": jtag_mut}, expect_pass=False),
        dict(work_dir=out_root / "sby", rtl_dir=dmi_rtl, top="DitDahA1DmiBridge",
             tag="dmi_bridge_prove", mode="prove", depth=10, engine="abc pdr",
             clock_signal="clock", multiclock=True, expect_pass=True),
        dict(work_dir=out_root / "sby", rtl_dir=dmi_rtl, top="DitDahA1DmiBridge",
             tag="dmi_bridge_cover", mode="cover", depth=36,
             clock_signal="clock", multiclock=True,
             include_safety=False, include_cover=True, expect_pass=True),
        dict(work_dir=out_root / "sby", rtl_dir=dmi_rtl, top="DitDahA1DmiBridge",
             tag="dmi_bridge_neg_resp_ready", mode="bmc", depth=16,
             clock_signal="clock", multiclock=True,
             mutated_files={"DitDahA1DmiBridge.sv": dmi_mut}, expect_pass=False),
        dict(work_dir=out_root / "sby", rtl_dir=axi_rtl, top="DitDahA1Axi",
             tag="axi_prove", mode="prove", depth=6, expect_pass=True),
        dict(work_dir=out_root / "sby", rtl_dir=axi_rtl, top="DitDahA1Axi",
             tag="axi_cover", mode="cover", depth=14, include_safety=False, include_cover=True, expect_pass=True),
        dict(work_dir=out_root / "sby", rtl_dir=axi_rtl, top="DitDahA1Axi",
             tag="axi_neg_aw_mutex", mode="bmc", depth=6,
             mutated_files={"DitDahA1Axi.sv": axi_mut}, expect_pass=False),
        dict(work_dir=out_root / "sby", rtl_dir=fab_rtl, top="DitDahA1MemoryFabric",
             tag="fabric_bmc", mode="bmc", depth=8, top_only=True, expect_pass=True),
        dict(work_dir=out_root / "sby", rtl_dir=fab_rtl, top="DitDahA1MemoryFabric",
             tag="fabric_cover", mode="cover", depth=14, top_only=True,
             include_safety=False, include_cover=True, expect_pass=True),
        dict(work_dir=out_root / "sby", rtl_dir=fab_rtl, top="DitDahA1MemoryFabric",
             tag="fabric_neg_ar_mux", mode="bmc", depth=8, top_only=True,
             mutated_files={"DitDahA1MemoryFabric.sv": fab_mut}, expect_pass=False),
        dict(work_dir=out_root / "sby", rtl_dir=axibr_rtl, top="DitDahA1CoherentLinkAxiBridge",
             tag="axi_bridge_prove", mode="prove", depth=4, expect_pass=True),
        dict(work_dir=out_root / "sby", rtl_dir=axibr_rtl, top="DitDahA1CoherentLinkAxiBridge",
             tag="axi_bridge_cover", mode="cover", depth=10, include_safety=False, include_cover=True, expect_pass=True),
        dict(work_dir=out_root / "sby", rtl_dir=axibr_rtl, top="DitDahA1CoherentLinkAxiBridge",
             tag="axi_bridge_neg_wstrb", mode="bmc", depth=6,
             mutated_files={"DitDahA1CoherentLinkAxiBridge.sv": axibr_mut}, expect_pass=False),
        # ChiExtSyntheke (Axi5MasterStub, Axi5SlaveStub, ChiSnfAxi5Port)
        dict(work_dir=out_root / "sby", rtl_dir=axi5_mstub_rtl, top="DitDahA1Axi5MasterStub",
             tag="axi5_mstub_prove", mode="prove", depth=4,
             clock_signal="clock_clock", reset_signal="reset_reset", expect_pass=True),
        dict(work_dir=out_root / "sby", rtl_dir=axi5_mstub_rtl, top="DitDahA1Axi5MasterStub",
             tag="axi5_mstub_cover", mode="cover", depth=4,
             clock_signal="clock_clock", reset_signal="reset_reset",
             include_safety=False, include_cover=True, expect_pass=True),
        dict(work_dir=out_root / "sby", rtl_dir=axi5_mstub_rtl, top="DitDahA1Axi5MasterStub",
             tag="axi5_mstub_neg_status", mode="bmc", depth=4,
             clock_signal="clock_clock", reset_signal="reset_reset",
             mutated_files={"DitDahA1Axi5MasterStub.sv": axi5_mstub_mut}, expect_pass=False),
        dict(work_dir=out_root / "sby", rtl_dir=axi5_sstub_rtl, top="DitDahA1Axi5SlaveStub",
             tag="axi5_sstub_prove", mode="prove", depth=4,
             clock_signal="clock_clock", reset_signal="reset_reset", expect_pass=True),
        dict(work_dir=out_root / "sby", rtl_dir=axi5_sstub_rtl, top="DitDahA1Axi5SlaveStub",
             tag="axi5_sstub_cover", mode="cover", depth=4,
             clock_signal="clock_clock", reset_signal="reset_reset",
             include_safety=False, include_cover=True, expect_pass=True),
        dict(work_dir=out_root / "sby", rtl_dir=axi5_sstub_rtl, top="DitDahA1Axi5SlaveStub",
             tag="axi5_sstub_neg_status", mode="bmc", depth=4,
             clock_signal="clock_clock", reset_signal="reset_reset",
             mutated_files={"DitDahA1Axi5SlaveStub.sv": axi5_sstub_mut}, expect_pass=False),
        dict(work_dir=out_root / "sby", rtl_dir=chi_snf_port_rtl, top="DitDahA1ChiSnfAxi5Port",
             tag="chi_snf_port_bmc", mode="bmc", depth=8, top_only=True,
             clock_signal="clock_clock", reset_signal="reset_reset", expect_pass=True),
        dict(work_dir=out_root / "sby", rtl_dir=chi_snf_port_rtl, top="DitDahA1ChiSnfAxi5Port",
             tag="chi_snf_port_cover", mode="cover", depth=16, top_only=True,
             clock_signal="clock_clock", reset_signal="reset_reset",
             include_safety=False, include_cover=True, expect_pass=True),
        dict(work_dir=out_root / "sby", rtl_dir=chi_snf_port_rtl, top="DitDahA1ChiSnfAxi5Port",
             tag="chi_snf_port_neg_awakeup", mode="bmc", depth=16, top_only=True,
             clock_signal="clock_clock", reset_signal="reset_reset",
             mutated_files={"DitDahA1ChiSnfAxi5Port.sv": chi_snf_port_mut}, expect_pass=False),
        # PowerCtrl CHI-E SYSCOREQ/SYSCOACK + Q-Channel proofs & negative control
        dict(work_dir=out_root / "sby", rtl_dir=pwr_sysco_rtl, top="DitDahA1PowerCtrl",
             tag="pwr_sysco_prove", mode="prove", depth=6, expect_pass=True),
        dict(work_dir=out_root / "sby", rtl_dir=pwr_sysco_rtl, top="DitDahA1PowerCtrl",
             tag="pwr_sysco_cover", mode="cover", depth=16,
             include_safety=False, include_cover=True, expect_pass=True),
        dict(work_dir=out_root / "sby", rtl_dir=pwr_sysco_rtl, top="DitDahA1PowerCtrl",
             tag="pwr_sysco_neg_req", mode="bmc", depth=12,
             mutated_files={"DitDahA1PowerCtrl.sv": pwr_sysco_mut}, expect_pass=False),
        # CHI-E RN-F SYSCOREQ/SYSCOACK 4-phase & zero-snoop-loss proofs & negative control
        dict(work_dir=out_root / "sby", rtl_dir=rnf_sysco_rtl, top="DitDahA1ChiRnf",
             tag="chi_rnf_sysco_prove", mode="prove", depth=6, top_only=True,
             extra_sv_files=[rnf_sysco_rtl / "formal/DitDahA1ChiRnf_Formal.sv", rnf_sysco_rtl / "formal/layers-DitDahA1ChiRnf-Formal.sv"],
             extra_slang_flags=["--single-unit"],
             clock_signal="clock_clock", reset_signal="reset_reset", expect_pass=True),
        dict(work_dir=out_root / "sby", rtl_dir=rnf_sysco_rtl, top="DitDahA1ChiRnf",
             tag="chi_rnf_sysco_cover", mode="cover", depth=12, top_only=True,
             extra_sv_files=[rnf_sysco_rtl / "formal/DitDahA1ChiRnf_Formal.sv", rnf_sysco_rtl / "formal/layers-DitDahA1ChiRnf-Formal.sv"],
             extra_slang_flags=["--single-unit"],
             clock_signal="clock_clock", reset_signal="reset_reset",
             include_safety=False, include_cover=True, expect_pass=True),
        dict(work_dir=out_root / "sby", rtl_dir=rnf_sysco_rtl, top="DitDahA1ChiRnf",
             tag="chi_rnf_sysco_neg_4phase", mode="bmc", depth=8, top_only=True,
             extra_sv_files=[rnf_sysco_rtl / "formal/DitDahA1ChiRnf_Formal.sv", rnf_sysco_rtl / "formal/layers-DitDahA1ChiRnf-Formal.sv"],
             extra_slang_flags=["--single-unit"],
             clock_signal="clock_clock", reset_signal="reset_reset",
             mutated_files={"DitDahA1ChiRnf.sv": rnf_sysco_mut}, expect_pass=False),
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
