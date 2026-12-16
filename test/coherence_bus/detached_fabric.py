# SPDX-FileCopyrightText: 2026 Huang Rui <vowstar@gmail.com>
# SPDX-License-Identifier: MIT
"""Elaboration, SV top-wrapper generation, and Verilator --assert compilation
for detached real DitDah-A1 CHI-E (Crossbar/Ring) and ClusterL2/HomeNode fabrics.
"""

from __future__ import annotations

import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys

REPO_ROOT = Path(__file__).resolve().parent.parent.parent
sys.path.insert(0, str(REPO_ROOT / "formal" / "chi_hnf_icn"))
sys.path.insert(0, str(REPO_ROOT / "test"))

from cluster import base_cluster_config, build_rtl  # noqa: E402


def elaborate_zaozi_module(
    *,
    generator: str,
    base_circuit: str,
    param_dict: dict,
    out_dir: Path,
    formal_layers: bool = True,
) -> Path:
    """Elaborate a standalone Zaozi @generator with custom base_circuit name + Formal/Safety layers."""
    out_dir = out_dir.resolve()
    work_dir = out_dir / "work"
    sv_dir = out_dir / "sv"
    for d in (work_dir, sv_dir):
        if d.exists():
            shutil.rmtree(d)
        d.mkdir(parents=True, exist_ok=True)
    param_path = work_dir / "parameter.json"
    param_path.write_text(json.dumps(param_dict, indent=2) + "\n")
    env = dict(
        os.environ,
        DITDAH_A1_SOURCE=str((REPO_ROOT / "ditdah_a1/src").resolve()),
        DITDAH_A1_GENERATOR=generator,
    )
    subprocess.run(["elaborate-ditdah-a1", "design", str(param_path)], cwd=work_dir, env=env, check=True)
    mlir_files = sorted(str(p.resolve()) for p in work_dir.glob("*.mlirbc"))
    linked = work_dir / f"{base_circuit}.linked.mlirbc"
    subprocess.run(
        ["firld", *mlir_files, "--base-circuit", base_circuit, "--no-mangle", "--emit-bytecode", "-o", str(linked)],
        check=True,
    )
    lowering_opts = "noAlwaysComb,disallowLocalVariables,locationInfoStyle=none"
    cmd = ["firtool", str(linked), "--split-verilog", "-disable-all-randomization"]
    if formal_layers:
        lowering_opts = "verifLabels," + lowering_opts
        cmd.append("--verification-flavor=sva")
    cmd += [f"--lowering-options={lowering_opts}", "-o", str(sv_dir)]
    subprocess.run(cmd, check=True)

    formal_dir = sv_dir / "formal"
    if formal_layers:
        formal_dir.mkdir(parents=True, exist_ok=True)
    formal_files: list[str] = []
    for path in list(sv_dir.iterdir()):
        if not path.is_file():
            continue
        is_formal = ("Formal" in path.name) and (path.name.startswith("layers-") or path.name.endswith(".sv"))
        if is_formal and formal_layers:
            shutil.move(str(path), str(formal_dir / path.name))
            formal_files.append(path.name)
        elif path.name.startswith(("layers-", "ref_")) or path.name.endswith("_DV.sv") or "_Formal" in path.name:
            path.unlink()
    if formal_layers:
        formal_files.sort()
        (formal_dir / "filelist.f").write_text("\n".join(formal_files) + ("\n" if formal_files else ""))
    sv_files = sorted(p.name for p in sv_dir.glob("*.sv"))
    (sv_dir / "filelist.f").write_text("\n".join(sv_files) + "\n")
    return sv_dir

CHI_CHANNEL_FIELDS = (
    ("flitPend", 1),
    ("flitV", 1),
    ("flit", None),
    ("lcrdv", 1),
)


def parse_sv_module_ports(sv_path: Path, module_name: str) -> list[tuple[str, int, str]]:
    """Parse (direction, width, name) tuples from a CIRCT-generated module header."""
    text = sv_path.read_text()
    m = re.search(rf"module\s+{re.escape(module_name)}\s*\((.*?)\);", text, re.S)
    if not m:
        raise RuntimeError(f"Could not find module {module_name} header in {sv_path}")
    body = m.group(1)
    ports: list[tuple[str, int, str]] = []
    cur_dir = ""
    cur_width = 1
    for raw_line in body.splitlines():
        line = re.sub(r"//.*", "", raw_line).strip().rstrip(",")
        if not line:
            continue
        dm = re.match(r"^(input|output|inout)\b(.*)$", line)
        if dm:
            cur_dir = dm.group(1)
            rest = dm.group(2).strip()
            wm = re.match(r"^(?:wire|logic)?\s*\[(\d+):(\d+)\]\s*(.+)$", rest)
            if wm:
                cur_width = int(wm.group(1)) - int(wm.group(2)) + 1
                names = wm.group(3)
            else:
                cur_width = 1
                names = re.sub(r"^(?:wire|logic)\s+", "", rest)
        else:
            wm = re.match(r"^\[(\d+):(\d+)\]\s*(.+)$", line)
            if wm:
                cur_width = int(wm.group(1)) - int(wm.group(2)) + 1
                names = wm.group(3)
            else:
                names = line
        for name in names.split(","):
            n = name.strip()
            if n:
                ports.append((cur_dir, cur_width, n))
    return ports


def _decl(direction: str, width: int, name: str) -> str:
    if width > 1:
        return f"  {direction} [{width - 1}:0] {name}"
    return f"  {direction} {name}"


def _wire_decl(width: int, name: str) -> str:
    if width > 1:
        return f"  wire [{width - 1}:0] {name};"
    return f"  wire {name};"


def _collect_formal_safety(sv_dir: Path, unit_top: str) -> tuple[list[Path], list[Path]]:
    """Return (formal_sv_files, include_dirs) for a unit's Formal/Safety SVA bind layer."""
    fdir = sv_dir / "formal"
    if not fdir.is_dir():
        return [], []
    svs: list[Path] = []
    parent_mod = fdir / f"{unit_top}_Formal.sv"
    safety_mod = fdir / f"{unit_top}_Formal_Safety.sv"
    safety_bind = fdir / f"layers-{unit_top}-Formal-Safety.sv"
    for p in (parent_mod, safety_mod, safety_bind):
        if p.is_file():
            svs.append(p)
    return svs, [fdir]


def _manifest_is_fresh(manifest_path: Path) -> bool:
    """Return True only if manifest.json exists, all SV files exist, and no RTL source is newer."""
    if not manifest_path.is_file():
        return False
    m_mtime = manifest_path.stat().st_mtime
    newest_src = Path(__file__).stat().st_mtime
    scala_dir = REPO_ROOT / "ditdah_a1" / "src"
    if scala_dir.is_dir():
        for sp in scala_dir.glob("*.scala"):
            st = sp.stat().st_mtime
            if st > newest_src:
                newest_src = st
    if m_mtime < newest_src:
        return False
    manifest = json.loads(manifest_path.read_text())
    return all(Path(p).is_file() for p in manifest.get("sv_files", []))


def elaborate_detached_chi_fabric(
    out_dir: Path,
    *,
    topology: str = "Crossbar",
    num_rnf: int = 2,
    dir_entries: int = 4,
    poc_entries: int = 4,
    lcredit_depth: int = 4,
    pipeline_stages: int = 1,
    enable_sysco: bool = True,
    formal_layers: bool = True,
) -> dict:
    """Elaborate real standalone CHI-E units (RN-F x N, RN-I, ICN, HN-F, SN-F)
    with optional Formal/Safety SVA layers and emit DetachedChiFabricTop.sv.
    """
    out_dir = out_dir.resolve()
    manifest_path = out_dir / "manifest.json"
    top_name = f"DetachedChiFabricTop_{topology}_{num_rnf}rnf"
    if _manifest_is_fresh(manifest_path):
        return json.loads(manifest_path.read_text())

    out_dir.mkdir(parents=True, exist_ok=True)
    rnf_ids = list(range(num_rnf))
    rni_id = 8
    hnf_id = 16
    snf_id = 32

    chi_cfg = {
        "nodeIdBits": 7,
        "txnIdBits": 12,
        "addrBits": 48,
        "dataBits": 256,
        "lCreditDepth": lcredit_depth,
        "pipelineStages": pipeline_stages,
        "enableDct": True,
        "enableDmt": True,
        "enableSysco": enable_sysco,
        "enableFormalLayers": False,
    }
    chi_no_sysco = dict(chi_cfg, enableSysco=False)

    unit_dirs: dict[str, tuple[str, Path]] = {}

    # 1. RN-F instances (unique module name per nodeId)
    for i in range(num_rnf):
        mod_name = f"DitDahA1ChiRnf_n{i}"
        sv_dir = elaborate_zaozi_module(
            generator="DitDahA1ChiRnf",
            base_circuit=mod_name,
            param_dict={
                "chi": chi_cfg,
                "mshrCount": 4,
                "nodeId": i,
                "defaultHomeNodeId": hnf_id,
                "linkPhysicalAddressBits": 56,
                "linkTxnIdBits": 6,
                "linkNodeIdBits": 4,
                "enableFormalLayers": formal_layers,
                "moduleNameOverride": mod_name,
            },
            out_dir=out_dir / f"rnf{i}",
            formal_layers=formal_layers,
        )
        unit_dirs[f"rnf{i}"] = (mod_name, sv_dir)

    # 2. RN-I IO-coherent DMA bridge
    rni_sv = elaborate_zaozi_module(
        generator="DitDahA1ChiRniDmaBridge",
        base_circuit="DitDahA1ChiRniDmaBridge",
        param_dict={
            "chi": chi_no_sysco,
            "axiAddressBits": 48,
            "axiDataBits": 256,
            "axiIdBits": 4,
            "axiRegionBits": 4,
            "maxOutstanding": 4,
            "srcNodeId": rni_id,
            "homeNodeId": hnf_id,
            "homeNodeCount": 1,
            "memoryRegions": [
                {
                    "base": "0",
                    "size": "268435456",
                    "readable": True,
                    "writable": True,
                    "executable": False,
                    "device": False,
                    "atomic": False,
                    "dataCacheable": True,
                }
            ],
            "enableFormalLayers": formal_layers,
        },
        out_dir=out_dir / "rni0",
        formal_layers=formal_layers,
    )
    unit_dirs["rni0"] = ("DitDahA1ChiRniDmaBridge", rni_sv)

    # 3. CHI ICN (Crossbar or Ring)
    icn_sv = elaborate_zaozi_module(
        generator="DitDahA1ChiIcn",
        base_circuit="DitDahA1ChiIcn",
        param_dict={
            "chi": chi_cfg,
            "topology": topology,
            "rnfNodeIds": rnf_ids,
            "rniNodeIds": [rni_id],
            "hnfNodeIds": [hnf_id],
            "snfNodeIds": [snf_id],
            "samRanges": [{"name": "dram0", "base": "0x0", "size": "0x10000000"}],
            "samHnfIndex": [0],
            "enableFormalLayers": formal_layers,
            "exportIdle": True,
        },
        out_dir=out_dir / "icn",
        formal_layers=formal_layers,
    )
    unit_dirs["icn"] = ("DitDahA1ChiIcn", icn_sv)

    # 4. CHI HN-F
    hnf_sv = elaborate_zaozi_module(
        generator="DitDahA1ChiHnf",
        base_circuit="DitDahA1ChiHnf",
        param_dict={
            "chi": chi_cfg,
            "hnfNodeId": hnf_id,
            "snfNodeId": snf_id,
            "rnfNodeIds": rnf_ids,
            "rniNodeIds": [rni_id],
            "pocEntries": poc_entries,
            "dirEntries": dir_entries,
            "dirWays": 1,
            "enableFormalLayers": formal_layers,
            "exportIdle": True,
        },
        out_dir=out_dir / "hnf0",
        formal_layers=formal_layers,
    )
    unit_dirs["hnf0"] = ("DitDahA1ChiHnf", hnf_sv)

    # 5. CHI SN-F -> AXI4 DRAM bridge
    snf_sv = elaborate_zaozi_module(
        generator="DitDahA1ChiSnfAxiBridge",
        base_circuit="DitDahA1ChiSnfAxiBridge",
        param_dict={
            "chi": chi_no_sysco,
            "axiAddressBits": 48,
            "axiDataBits": 256,
            "axiIdBits": 4,
            "axiRegionBits": 4,
            "slots": 4,
            "nodeId": snf_id,
            "enableDmt": True,
            "enableEarlyWriteAck": False,
            "enableFormalLayers": formal_layers,
        },
        out_dir=out_dir / "snf0",
        formal_layers=formal_layers,
    )
    unit_dirs["snf0"] = ("DitDahA1ChiSnfAxiBridge", snf_sv)

    # Parse all unit port tables so top wrapper is guaranteed width-exact
    unit_ports: dict[str, list[tuple[str, int, str]]] = {}
    for key, (mod_name, sv_dir) in unit_dirs.items():
        unit_ports[key] = parse_sv_module_ports(sv_dir / f"{mod_name}.sv", mod_name)

    # Build DetachedChiFabricTop.sv
    top_ports: list[str] = ["  input clock", "  input reset"]
    wires: list[str] = []
    wire_set: set[str] = set()

    def ensure_wire(name: str, width: int) -> None:
        if name not in wire_set:
            wire_set.add(name)
            wires.append(_wire_decl(width, name))

    def map_port(inst: str, pname: str, direction: str, width: int) -> str:
        if pname == "clock_clock":
            return "clock"
        if pname == "reset_reset":
            return "reset"
        # Internal CHI links
        if inst.startswith("rnf") and pname.startswith("chi_"):
            wname = f"w_{inst}_chi_{pname[4:]}"
            ensure_wire(wname, width)
            return wname
        if inst == "icn" and re.match(r"^rnf\d+_", pname):
            idx, rest = pname.split("_", 1)
            wname = f"w_{idx}_chi_{rest}"
            ensure_wire(wname, width)
            return wname
        if inst == "rni0" and pname.startswith("chi_"):
            wname = f"w_rni0_chi_{pname[4:]}"
            ensure_wire(wname, width)
            return wname
        if inst == "icn" and pname.startswith("rni0_"):
            wname = f"w_rni0_chi_{pname[5:]}"
            ensure_wire(wname, width)
            return wname
        if inst == "hnf0" and pname.startswith("icn_"):
            wname = f"w_hnf0_icn_{pname[4:]}"
            ensure_wire(wname, width)
            return wname
        if inst == "icn" and pname.startswith("hnf0_"):
            wname = f"w_hnf0_icn_{pname[5:]}"
            ensure_wire(wname, width)
            return wname
        if inst == "hnf0" and pname == "snpTgt_nodeId":
            ensure_wire("w_hnf0_snpTgt", width)
            return "w_hnf0_snpTgt"
        if inst == "icn" and pname == "hnfSnpTgt0_nodeId":
            ensure_wire("w_hnf0_snpTgt", width)
            return "w_hnf0_snpTgt"
        if inst == "hnf0" and pname.startswith("mem_"):
            wname = f"w_hnf0_mem_{pname[4:]}"
            ensure_wire(wname, width)
            return wname
        if inst == "icn" and pname.startswith("hnfMem0_"):
            wname = f"w_hnf0_mem_{pname[8:]}"
            ensure_wire(wname, width)
            return wname
        if inst == "snf0" and pname.startswith("chi_"):
            wname = f"w_snf0_chi_{pname[4:]}"
            ensure_wire(wname, width)
            return wname
        if inst == "icn" and pname.startswith("snf0_"):
            wname = f"w_snf0_chi_{pname[5:]}"
            ensure_wire(wname, width)
            return wname

        # External ports exposed to C++ single-cycle driver
        if inst.startswith("rnf") and (
            pname.startswith("cluster_")
            or pname in ("linkEnable", "syscoReqIn", "syscoAckOut", "idle", "activeMshrs")
        ):
            ext = f"{inst}_{pname}"
            top_ports.append(_decl(direction, width, ext))
            return ext
        if inst == "rni0" and (pname.startswith("dmaAxi_") or pname in ("txEnable", "idle")):
            ext = f"rni0_{pname}"
            top_ports.append(_decl(direction, width, ext))
            return ext
        if inst == "snf0" and (pname.startswith("axi_") or pname in ("txEnable", "idle")):
            ext = f"snf0_{pname}"
            top_ports.append(_decl(direction, width, ext))
            return ext
        if inst in ("icn", "hnf0") and pname == "idle":
            ext = f"{inst}_idle"
            top_ports.append(_decl(direction, width, ext))
            return ext
        # Unused telemetry outputs left unconnected (or tied off if input)
        if direction == "output":
            return ""
        return f"{width}'d0"

    inst_blocks: list[str] = []
    for key, (mod_name, _sv_dir) in unit_dirs.items():
        conns = []
        for direction, width, pname in unit_ports[key]:
            sig = map_port(key, pname, direction, width)
            conns.append(f"    .{pname}({sig})")
        inst_blocks.append(f"  {mod_name} u_{key} (\n" + ",\n".join(conns) + "\n  );")

    # Expose internal RX SNP flitV + sysco monitor wires for RN-F 0..N-1 so C++ can verify zero-snoop-when-disconnected
    mon_assigns: list[str] = []
    for i in range(num_rnf):
        top_ports.append(f"  output rnf{i}_mon_rxSnp_flitV")
        mon_assigns.append(f"  assign rnf{i}_mon_rxSnp_flitV = w_rnf{i}_chi_rxSnp_flitV;")
        if enable_sysco:
            top_ports.append(f"  output rnf{i}_mon_txSyscoReq")
            top_ports.append(f"  output rnf{i}_mon_txSyscoAck")
            mon_assigns.append(f"  assign rnf{i}_mon_txSyscoReq = w_rnf{i}_chi_txSyscoReq;")
            mon_assigns.append(f"  assign rnf{i}_mon_txSyscoAck = w_rnf{i}_chi_txSyscoAck;")

    sv_lines = [
        "// SPDX-" + "FileCopyrightText: 2026 Huang Rui <vowstar@gmail.com>",
        "// SPDX-" + "License-Identifier: MIT",
        f"module {top_name} (",
        ",\n".join(top_ports),
        ");",
        "",
        *wires,
        "",
        *mon_assigns,
        "",
        *inst_blocks,
        "endmodule",
        "",
    ]
    top_sv = out_dir / f"{top_name}.sv"
    top_sv.write_text("\n".join(sv_lines))

    # Deduplicate shared RTL modules (e.g. DitDahA1ChiLinkFsm.sv, DitDahA1ChiLinkSlice_*.sv)
    seen_basenames: set[str] = set()
    rtl_svs: list[Path] = []
    formal_svs: list[Path] = []
    inc_dirs: list[Path] = []
    for key, (mod_name, sv_dir) in unit_dirs.items():
        for name in (sv_dir / "filelist.f").read_text().splitlines():
            name = name.strip()
            if not name or name in seen_basenames:
                continue
            seen_basenames.add(name)
            rtl_svs.append(sv_dir / name)
        if formal_layers:
            fsvs, fdirs = _collect_formal_safety(sv_dir, mod_name)
            formal_svs.extend(fsvs)
            inc_dirs.extend(fdirs)
    rtl_svs.append(top_sv)

    manifest = {
        "top": top_name,
        "topology": topology,
        "num_rnf": num_rnf,
        "enable_sysco": enable_sysco,
        "formal_layers": formal_layers,
        "sv_files": [str(p) for p in rtl_svs + formal_svs],
        "include_dirs": [str(d) for d in dict.fromkeys(inc_dirs)],
    }
    manifest_path.write_text(json.dumps(manifest, indent=2) + "\n")
    return manifest


def elaborate_detached_cluster_l2_bank(
    out_dir: Path,
    *,
    harts: int = 4,
    l2_bytes: int = 131072,
    enable_power_ctrl: bool = True,
    formal_layers: bool = True,
) -> dict:
    """Elaborate real standalone DitDahA1ClusterL2Bank with Formal/Safety SVA layers."""
    out_dir = out_dir.resolve()
    manifest_path = out_dir / "manifest.json"
    top = "DitDahA1ClusterL2Bank" if harts >= 4 else f"DitDahA1ClusterL2Bank_{harts}h"
    if _manifest_is_fresh(manifest_path):
        return json.loads(manifest_path.read_text())

    cfg = base_cluster_config(harts=harts, l2_bytes=l2_bytes, vector=False)
    cfg["enablePowerControl"] = enable_power_ctrl
    cfg["enableCoherentDmaPort"] = False
    rtl_dir = build_rtl(cfg, "DitDahA1ClusterL2Bank", out_dir, formal_layers=formal_layers)

    rtl_svs = [rtl_dir / name.strip() for name in (rtl_dir / "filelist.f").read_text().splitlines() if name.strip()]
    formal_svs: list[Path] = []
    inc_dirs: list[Path] = []
    if formal_layers:
        fsvs, fdirs = _collect_formal_safety(rtl_dir, top)
        formal_svs.extend(fsvs)
        inc_dirs.extend(fdirs)

    manifest = {
        "top": top,
        "harts": harts,
        "l2_bytes": l2_bytes,
        "formal_layers": formal_layers,
        "sv_files": [str(p) for p in rtl_svs + formal_svs],
        "include_dirs": [str(d) for d in dict.fromkeys(inc_dirs)],
    }
    manifest_path.write_text(json.dumps(manifest, indent=2) + "\n")
    return manifest


def elaborate_detached_cluster_homenode(
    out_dir: Path,
    *,
    harts_per_cluster: int = 4,
    l2_bytes: int = 131072,
    enable_power_ctrl: bool = True,
    formal_layers: bool = True,
) -> dict:
    """Elaborate 2 real DitDahA1ClusterL2Bank instances wired to real DitDahA1HomeNode
    + DitDahA1CoherentLinkAxiBridge with Formal/Safety SVA layers enabled.
    """
    out_dir = out_dir.resolve()
    manifest_path = out_dir / "manifest.json"
    top_name = "DetachedClusterHomeNodeTop"
    if _manifest_is_fresh(manifest_path):
        return json.loads(manifest_path.read_text())

    out_dir.mkdir(parents=True, exist_ok=True)
    # 8 harts -> clusterCount = 2 (Cluster 0: harts 0..3, Cluster 1: harts 4..7), 2 HomeNodes
    cfg = base_cluster_config(harts=8, l2_bytes=l2_bytes, vector=False)
    cfg["enablePowerControl"] = enable_power_ctrl
    cfg["l3CacheBytes"] = 0

    l2_rtl = build_rtl(cfg, "DitDahA1ClusterL2Bank", out_dir / "l2", formal_layers=formal_layers)
    hn_rtl = build_rtl(cfg, "DitDahA1HomeNode", out_dir / "hn", formal_layers=formal_layers)
    br_rtl = build_rtl(cfg, "DitDahA1CoherentLinkAxiBridge", out_dir / "br", formal_layers=formal_layers)

    l2_ports = parse_sv_module_ports(l2_rtl / "DitDahA1ClusterL2Bank.sv", "DitDahA1ClusterL2Bank")
    hn_ports = parse_sv_module_ports(hn_rtl / "DitDahA1HomeNode.sv", "DitDahA1HomeNode")
    br_ports = parse_sv_module_ports(br_rtl / "DitDahA1CoherentLinkAxiBridge.sv", "DitDahA1CoherentLinkAxiBridge")

    # Build a clean 2-cluster-to-1-HomeNode lossless CoherentLink interconnect wrapper
    top_ports: list[str] = ["  input clock", "  input reset"]
    wires: list[str] = []
    wire_set: set[str] = set()

    def ensure_wire(name: str, width: int) -> None:
        if name not in wire_set:
            wire_set.add(name)
            wires.append(_wire_decl(width, name))

    # Collect link field definitions from DitDahA1ClusterL2Bank
    link_fields: dict[str, list[tuple[str, int, str]]] = {
        "req": [], "snp": [], "rspOut": [], "rspIn": [], "datOut": [], "datIn": []
    }
    for d, w, n in l2_ports:
        for ch in link_fields:
            pfx = f"link_{ch}_"
            if n.startswith(pfx):
                link_fields[ch].append((d, w, n[len(pfx):]))

    inst_blocks: list[str] = []
    # Two ClusterL2Bank instances (c0, c1), both bankId=0, clusterId=0/1
    for c in (0, 1):
        conns = []
        for d, w, n in l2_ports:
            if n == "clock":
                sig = "clock"
            elif n == "reset":
                sig = "reset"
            elif n == "bankId":
                sig = "2'd0"
            elif n == "clusterId":
                sig = f"2'd{c}"
            elif n.startswith("link_"):
                sig = f"w_c{c}_{n}"
                ensure_wire(sig, w)
            else:
                sig = f"c{c}_{n}"
                top_ports.append(_decl(d, w, sig))
            conns.append(f"    .{n}({sig})")
        inst_blocks.append(f"  DitDahA1ClusterL2Bank u_c{c} (\n" + ",\n".join(conns) + "\n  );")

    # HomeNode instance (hnId=0)
    hn_conns = []
    for d, w, n in hn_ports:
        if n == "clock":
            sig = "clock"
        elif n == "reset":
            sig = "reset"
        elif n == "hnId":
            sig = "2'd0"
        elif n.startswith("rn_"):
            sig = f"w_hn_{n}"
            ensure_wire(sig, w)
        elif n.startswith("mem_"):
            sig = f"w_mem_{n[4:]}"
            ensure_wire(sig, w)
        else:
            sig = f"hn_{n}"
            top_ports.append(_decl(d, w, sig))
        hn_conns.append(f"    .{n}({sig})")
    inst_blocks.append("  DitDahA1HomeNode u_hn (\n" + ",\n".join(hn_conns) + "\n  );")

    # CoherentLinkAxiBridge instance
    br_conns = []
    for d, w, n in br_ports:
        if n == "clock":
            sig = "clock"
        elif n == "reset":
            sig = "reset"
        elif n.startswith("link_"):
            sig = f"w_mem_{n[5:]}"
            ensure_wire(sig, w)
        elif n.startswith("axi_"):
            sig = n
            top_ports.append(_decl(d, w, sig))
        elif d == "input":
            sig = f"{w}'d0"
        else:
            sig = ""
        br_conns.append(f"    .{n}({sig})")
    inst_blocks.append("  DitDahA1CoherentLinkAxiBridge u_br (\n" + ",\n".join(br_conns) + "\n  );")

    # Build stall-locked 2-to-1 / 1-to-2 CoherentLink switch connecting c0, c1, and hn
    # (including direct C2C CompDataFwd routing when c0/c1 sends datOut with dstId == 0 or 1!)
    switch_lines = [
        "  // --- Stall-locked 2-Cluster <-> HomeNode CoherentLink Switch (with direct C2C forwarding) ---",
        "  // 1. REQ (c0, c1 -> hn) with round-robin + stall lock",
        "  reg req_rr, req_lock, req_lock_sel;",
        "  wire req_sel = req_lock ? req_lock_sel : (req_rr ? (w_c1_link_req_valid ? 1'b1 : 1'b0) : (w_c0_link_req_valid ? 1'b0 : 1'b1));",
        "  assign w_hn_rn_req_valid = req_sel ? w_c1_link_req_valid : w_c0_link_req_valid;",
        "  assign w_c0_link_req_ready = (!req_sel) & w_hn_rn_req_ready;",
        "  assign w_c1_link_req_ready = ( req_sel) & w_hn_rn_req_ready;",
    ]
    for _d, _w, f in link_fields["req"]:
        if f in ("valid", "ready"):
            continue
        switch_lines.append(f"  assign w_hn_rn_req_{f} = req_sel ? w_c1_link_req_{f} : w_c0_link_req_{f};")
    switch_lines += [
        "  always @(posedge clock) begin",
        "    if (reset) begin req_rr <= 1'b0; req_lock <= 1'b0; req_lock_sel <= 1'b0; end",
        "    else if (w_hn_rn_req_valid) begin",
        "      if (w_hn_rn_req_ready) begin req_lock <= 1'b0; req_rr <= ~req_sel; end",
        "      else begin req_lock <= 1'b1; req_lock_sel <= req_sel; end",
        "    end",
        "  end",
        "",
        "  // 2. SNP (hn -> c0 or c1 by dstId[0])",
        "  wire snp_to_c1 = w_hn_rn_snp_bits_dstId[0];",
        "  assign w_c0_link_snp_valid = w_hn_rn_snp_valid & ~snp_to_c1;",
        "  assign w_c1_link_snp_valid = w_hn_rn_snp_valid &  snp_to_c1;",
        "  assign w_hn_rn_snp_ready   = snp_to_c1 ? w_c1_link_snp_ready : w_c0_link_snp_ready;",
    ]
    for _d, _w, f in link_fields["snp"]:
        if f in ("valid", "ready"):
            continue
        switch_lines.append(f"  assign w_c0_link_snp_{f} = w_hn_rn_snp_{f};")
        switch_lines.append(f"  assign w_c1_link_snp_{f} = w_hn_rn_snp_{f};")

    switch_lines += [
        "",
        "  // 3. RSP_OUT (c0, c1 -> hn) with round-robin + stall lock",
        "  reg rsp_rr, rsp_lock, rsp_lock_sel;",
        "  wire rsp_sel = rsp_lock ? rsp_lock_sel : (rsp_rr ? (w_c1_link_rspOut_valid ? 1'b1 : 1'b0) : (w_c0_link_rspOut_valid ? 1'b0 : 1'b1));",
        "  assign w_hn_rn_rspOut_valid = rsp_sel ? w_c1_link_rspOut_valid : w_c0_link_rspOut_valid;",
        "  assign w_c0_link_rspOut_ready = (!rsp_sel) & w_hn_rn_rspOut_ready;",
        "  assign w_c1_link_rspOut_ready = ( rsp_sel) & w_hn_rn_rspOut_ready;",
    ]
    for _d, _w, f in link_fields["rspOut"]:
        if f in ("valid", "ready"):
            continue
        switch_lines.append(f"  assign w_hn_rn_rspOut_{f} = rsp_sel ? w_c1_link_rspOut_{f} : w_c0_link_rspOut_{f};")
    switch_lines += [
        "  always @(posedge clock) begin",
        "    if (reset) begin rsp_rr <= 1'b0; rsp_lock <= 1'b0; rsp_lock_sel <= 1'b0; end",
        "    else if (w_hn_rn_rspOut_valid) begin",
        "      if (w_hn_rn_rspOut_ready) begin rsp_lock <= 1'b0; rsp_rr <= ~rsp_sel; end",
        "      else begin rsp_lock <= 1'b1; rsp_lock_sel <= rsp_sel; end",
        "    end",
        "  end",
        "",
        "  // 4. RSP_IN (hn -> c0 or c1 by dstId[0])",
        "  wire rspin_to_c1 = w_hn_rn_rspIn_bits_dstId[0];",
        "  assign w_c0_link_rspIn_valid = w_hn_rn_rspIn_valid & ~rspin_to_c1;",
        "  assign w_c1_link_rspIn_valid = w_hn_rn_rspIn_valid &  rspin_to_c1;",
        "  assign w_hn_rn_rspIn_ready   = rspin_to_c1 ? w_c1_link_rspIn_ready : w_c0_link_rspIn_ready;",
    ]
    for _d, _w, f in link_fields["rspIn"]:
        if f in ("valid", "ready"):
            continue
        switch_lines.append(f"  assign w_c0_link_rspIn_{f} = w_hn_rn_rspIn_{f};")
        switch_lines.append(f"  assign w_c1_link_rspIn_{f} = w_hn_rn_rspIn_{f};")

    # 5. DAT routing:
    # - c0 datOut goes to hn (dstId[2]==1) OR directly to c1 datIn (dstId==4'd1, C2C CompDataFwd!)
    # - c1 datOut goes to hn (dstId[2]==1) OR directly to c0 datIn (dstId==4'd0, C2C CompDataFwd!)
    # - hn datIn goes to c0 (dstId==4'd0) OR c1 (dstId==4'd1)
    # All datIn sinks on c0, c1, hn are unconditionally ready (Class-2), and frame locks protect multi-beat!
    switch_lines += [
        "",
        "  // 5a. DAT_OUT -> HN (c0/c1 to hn where dstId[2]==1, frame-locked)",
        "  wire c0_dat_to_hn = w_c0_link_datOut_valid & w_c0_link_datOut_bits_dstId[2];",
        "  wire c1_dat_to_hn = w_c1_link_datOut_valid & w_c1_link_datOut_bits_dstId[2];",
        "  wire c0_dat_to_c1 = w_c0_link_datOut_valid & ~w_c0_link_datOut_bits_dstId[2];",
        "  wire c1_dat_to_c0 = w_c1_link_datOut_valid & ~w_c1_link_datOut_bits_dstId[2];",
        "  reg dat_hn_rr, dat_hn_lock, dat_hn_lock_sel;",
        "  wire dat_hn_sel = dat_hn_lock ? dat_hn_lock_sel : (dat_hn_rr ? (c1_dat_to_hn ? 1'b1 : 1'b0) : (c0_dat_to_hn ? 1'b0 : 1'b1));",
        "  assign w_hn_rn_datOut_valid = dat_hn_sel ? c1_dat_to_hn : c0_dat_to_hn;",
    ]
    for _d, _w, f in link_fields["datOut"]:
        if f in ("valid", "ready"):
            continue
        switch_lines.append(f"  assign w_hn_rn_datOut_{f} = dat_hn_sel ? w_c1_link_datOut_{f} : w_c0_link_datOut_{f};")
    switch_lines += [
        "  always @(posedge clock) begin",
        "    if (reset) begin dat_hn_rr <= 1'b0; dat_hn_lock <= 1'b0; dat_hn_lock_sel <= 1'b0; end",
        "    else if (w_hn_rn_datOut_valid) begin",
        "      if (w_hn_rn_datOut_ready && w_hn_rn_datOut_bits_last) begin dat_hn_lock <= 1'b0; dat_hn_rr <= ~dat_hn_sel; end",
        "      else begin dat_hn_lock <= 1'b1; dat_hn_lock_sel <= dat_hn_sel; end",
        "    end",
        "  end",
        "",
        "  // 5b. DAT_IN -> c0 (from hn OR C2C c1, frame-locked) and -> c1 (from hn OR C2C c0, frame-locked)",
        "  wire hn_dat_to_c0 = w_hn_rn_datIn_valid & ~w_hn_rn_datIn_bits_dstId[0];",
        "  wire hn_dat_to_c1 = w_hn_rn_datIn_valid &  w_hn_rn_datIn_bits_dstId[0];",
        "  reg d0_lock, d0_lock_c1, d1_lock, d1_lock_c0;",
        "  wire d0_from_c1 = d0_lock ? d0_lock_c1 : (c1_dat_to_c0 ? 1'b1 : 1'b0);",
        "  wire d1_from_c0 = d1_lock ? d1_lock_c0 : (c0_dat_to_c1 ? 1'b1 : 1'b0);",
        "  assign w_c0_link_datIn_valid = d0_from_c1 ? c1_dat_to_c0 : hn_dat_to_c0;",
        "  assign w_c1_link_datIn_valid = d1_from_c0 ? c0_dat_to_c1 : hn_dat_to_c1;",
    ]
    for _d, _w, f in link_fields["datIn"]:
        if f in ("valid", "ready"):
            continue
        switch_lines.append(f"  assign w_c0_link_datIn_{f} = d0_from_c1 ? w_c1_link_datOut_{f} : w_hn_rn_datIn_{f};")
        switch_lines.append(f"  assign w_c1_link_datIn_{f} = d1_from_c0 ? w_c0_link_datOut_{f} : w_hn_rn_datIn_{f};")
    switch_lines += [
        "  assign w_c0_link_datOut_ready = c0_dat_to_hn ? ((!dat_hn_sel) & w_hn_rn_datOut_ready) : (d1_from_c0 & w_c1_link_datIn_ready);",
        "  assign w_c1_link_datOut_ready = c1_dat_to_hn ? (( dat_hn_sel) & w_hn_rn_datOut_ready) : (d0_from_c1 & w_c0_link_datIn_ready);",
        "  assign w_hn_rn_datIn_ready    = w_hn_rn_datIn_bits_dstId[0] ? ((!d1_from_c0) & w_c1_link_datIn_ready) : ((!d0_from_c1) & w_c0_link_datIn_ready);",
        "  always @(posedge clock) begin",
        "    if (reset) begin d0_lock <= 1'b0; d0_lock_c1 <= 1'b0; d1_lock <= 1'b0; d1_lock_c0 <= 1'b0; end",
        "    else begin",
        "      if (w_c0_link_datIn_valid) begin",
        "        if (w_c0_link_datIn_ready && w_c0_link_datIn_bits_last) d0_lock <= 1'b0;",
        "        else begin d0_lock <= 1'b1; d0_lock_c1 <= d0_from_c1; end",
        "      end",
        "      if (w_c1_link_datIn_valid) begin",
        "        if (w_c1_link_datIn_ready && w_c1_link_datIn_bits_last) d1_lock <= 1'b0;",
        "        else begin d1_lock <= 1'b1; d1_lock_c0 <= d1_from_c0; end",
        "      end",
        "    end",
        "  end",
    ]

    sv_lines = [
        "// SPDX-" + "FileCopyrightText: 2026 Huang Rui <vowstar@gmail.com>",
        "// SPDX-" + "License-Identifier: MIT",
        f"module {top_name} (",
        ",\n".join(top_ports),
        ");",
        "",
        *wires,
        "",
        *switch_lines,
        "",
        *inst_blocks,
        "endmodule",
        "",
    ]
    top_sv = out_dir / f"{top_name}.sv"
    top_sv.write_text("\n".join(sv_lines))

    seen: set[str] = set()
    rtl_svs: list[Path] = []
    formal_svs: list[Path] = []
    inc_dirs: list[Path] = []
    for unit_top, rdir in (
        ("DitDahA1ClusterL2Bank", l2_rtl),
        ("DitDahA1HomeNode", hn_rtl),
        ("DitDahA1CoherentLinkAxiBridge", br_rtl),
    ):
        for name in (rdir / "filelist.f").read_text().splitlines():
            name = name.strip()
            if not name or name in seen:
                continue
            seen.add(name)
            rtl_svs.append(rdir / name)
        if formal_layers:
            fsvs, fdirs = _collect_formal_safety(rdir, unit_top)
            formal_svs.extend(fsvs)
            inc_dirs.extend(fdirs)
    rtl_svs.append(top_sv)

    manifest = {
        "top": top_name,
        "formal_layers": formal_layers,
        "sv_files": [str(p) for p in rtl_svs + formal_svs],
        "include_dirs": [str(d) for d in dict.fromkeys(inc_dirs)],
    }
    manifest_path.write_text(json.dumps(manifest, indent=2) + "\n")
    return manifest


def compile_verilator_with_sva(
    manifest: dict,
    cpp_path: Path,
    build_dir: Path,
    *,
    enable_assert: bool = True,
) -> Path:
    """Compile a detached fabric manifest + C++ driver with Verilator (--assert active)."""
    build_dir = build_dir.resolve()
    obj_dir = build_dir / "obj_dir"
    top = manifest["top"]
    exe = obj_dir / f"V{top}"
    build_dir.mkdir(parents=True, exist_ok=True)
    jobs = str(min(8, os.cpu_count() or 4))
    cmd = [
        "verilator",
        "--cc",
        "--exe",
        "--build",
        "-j", jobs,
        "--build-jobs", jobs,
        "--top-module", top,
        "--x-assign", "fast",
        "--x-initial", "fast",
        "-Wno-fatal",
        "-O1",
        "-CFLAGS", "-O1 -std=c++17",
        "--Mdir", str(obj_dir),
    ]
    if enable_assert:
        cmd.append("--assert")
    else:
        cmd.append("--noassert")
    for inc in manifest.get("include_dirs", []):
        cmd.append(f"-I{inc}")
    cmd.extend(manifest["sv_files"])
    cmd.append(str(cpp_path))
    subprocess.run(cmd, check=True)
    return exe
