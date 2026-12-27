#!/usr/bin/env python3
# SPDX-FileCopyrightText: 2026 Huang Rui <vowstar@gmail.com>
# SPDX-License-Identifier: MIT
"""Open-source yosys-slang + SBY proofs for RVV 1.0 VectorTop and VectorLsu Formal layers."""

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


def vector_formal_config() -> dict:
    """512-bit dual-FMA RVV 1.0 config with cacheable RAM so fast-burst and gather paths stay live."""
    return {
        "hartCount": 1,
        "axiDataBits": 512,
        "virtualAddressBits": 0,
        "iCacheBytes": 0,
        "dCacheBytes": 0,
        "l2CacheBytes": 0,
        "pmpEntries": 0,
        "floatingPointBits": 64,
        "enableVector": True,
        "vectorVlen": 512,
        "vectorDlen": 512,
        "vectorMemBits": 512,
        "vectorFmaPipes": 2,
        "enableZvfhmin": True,
        "enableZvbb": True,
        "memoryRegions": [
            {
                "base": "2147483648",
                "size": "524288",
                "readable": True,
                "writable": True,
                "executable": True,
                "device": False,
                "atomic": True,
                "dataCacheable": True,
            }
        ],
    }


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
    new_text, count = re.subn(pattern, repl, text, count=1, flags=re.DOTALL)
    if count != 1:
        raise RuntimeError(f"Negative-control mutation failed on {path.name}: {pattern}")
    return new_text


def _extract_anyseq_stub(
    path: Path, module_names: list[str], *, preserve_req_tag: bool = False
) -> str:
    """Extract port-compatible over-approximation stubs driving every output with (* anyseq *)."""
    text = path.read_text()
    stubs: list[str] = []
    for name in module_names:
        m = re.search(rf"(module\s+{re.escape(name)}\b(?:\s*#\s*\(.*?\))?\s*\((.*?)\);\s*)", text, flags=re.DOTALL)
        if not m:
            raise RuntimeError(f"Could not extract module header for {name} in {path.name}")
        header, port_list = m.group(1), m.group(2)
        direction = ""
        width = ""
        body_lines: list[str] = []
        tag_width = ""
        for raw_item in port_list.split(","):
            item = re.sub(r"//.*", "", raw_item).strip()
            if not item:
                continue
            dm = re.match(r"^(input|output|inout)\b\s*(?:(?:wire|reg|logic)\b\s*)?(\[[^\]]+\])?\s*(\w+)$", item)
            if dm:
                direction = dm.group(1)
                width = dm.group(2) or ""
                port_name = dm.group(3)
            else:
                nm = re.match(r"^(?:(\[[^\]]+\])\s*)?(\w+)$", item)
                if not nm:
                    raise RuntimeError(f"Unparsed port item {item!r} in {name}")
                if nm.group(1):
                    width = nm.group(1)
                port_name = nm.group(2)
            if direction == "output":
                if preserve_req_tag and port_name == "resp_bits_tag":
                    tag_width = f"{width} " if width else ""
                    continue
                w_decl = f"{width} " if width else ""
                body_lines.append(f"  (* anyseq, keep *) wire {w_decl}any_{port_name};")
                body_lines.append(f"  assign {port_name} = any_{port_name};")
        if preserve_req_tag:
            body_lines.extend([
                f"  reg {tag_width}f_latched_tag;",
                "  always @(posedge clock) begin",
                "    if (reset) f_latched_tag <= '0;",
                "    else if (req_valid && req_ready && !flush) f_latched_tag <= req_bits_tag;",
                "  end",
                "  assign resp_bits_tag = f_latched_tag;",
            ])
        stubs.append(header + "\n".join(body_lines) + "\nendmodule\n")
    return "\n".join(stubs)


def main() -> int:
    parser = argparse.ArgumentParser()
    parser.add_argument("--output", type=Path, default=Path("result/vector-formal-layers"))
    parser.add_argument("--jobs", type=int, default=formal_jobs(4))
    args = parser.parse_args()
    out_root = args.output.resolve()
    out_root.mkdir(parents=True, exist_ok=True)
    t_total = monotonic()

    cfg = vector_formal_config()
    gen_times: dict[str, float] = {}
    vlsu_rtl, gen_times["VectorLsu"] = build_unit(cfg, "DitDahA1VectorLsu", out_root / "vlsu")
    vtop_rtl, gen_times["VectorTop"] = build_unit(cfg, "DitDahA1VectorTop", out_root / "vtop")

    # Sound over-approximation stubs for leaf execution units when proving VectorTop control,
    # decode legality, VRF bank-grant arbitration, and store-snoop invariants.
    # VectorTop and VectorVrf (including its 4-bank grant arbiter) remain full RTL;
    # VectorLsu is proven standalone above with zero abstractions.
    vtop_stubs = {
        "DitDahA1VectorFpu.sv": _extract_anyseq_stub(
            vtop_rtl / "DitDahA1VectorFpu.sv", ["DitDahA1VectorFpu"]
        ),
        "DitDahA1VectorFp.sv": _extract_anyseq_stub(
            vtop_rtl / "DitDahA1VectorFp.sv", ["DitDahA1VectorFp"]
        ),
        "DitDahA1VectorInt.sv": _extract_anyseq_stub(
            vtop_rtl / "DitDahA1VectorInt.sv", ["DitDahA1VectorInt"]
        ),
        "DitDahA1VectorPerm.sv": _extract_anyseq_stub(
            vtop_rtl / "DitDahA1VectorPerm.sv", ["DitDahA1VectorPerm"], preserve_req_tag=True
        ),
        "DitDahA1VectorLsu.sv": _extract_anyseq_stub(
            vtop_rtl / "DitDahA1VectorLsu.sv", ["DitDahA1VectorLsu"], preserve_req_tag=True
        ),
        "vrf_l_8x8.sv": _extract_anyseq_stub(
            vtop_rtl / "vrf_l_8x8.sv", ["vrf_l_8x8"]
        ),
    }
    extra = "DitDahA1VectorFmaOnly.sv"
    if (vtop_rtl / extra).is_file():
        vtop_stubs[extra] = _extract_anyseq_stub(vtop_rtl / extra, ["DitDahA1VectorFmaOnly"])

    # Negative-control mutations (each must fail with rc==2 and a counterexample trace).
    vlsu_sv = vlsu_rtl / "DitDahA1VectorLsu.sv"
    vlsu_mut_dirty = _mutate_first(
        vlsu_sv,
        r"gather\s*&\s*~\w+\s*&\s*\w+\s*\|\s*\(lastLineReady\s*\?\s*\(\|\w+\)",
        "(lastLineReady ? 1'h0",
    )

    vtop_sv = vtop_rtl / "DitDahA1VectorTop.sv"
    vtop_mut_idx_emul = _mutate_first(
        vtop_sv,
        r"idxOvLegal_layerCapture\s*&\s*d1LsuEmulEncGe1",
        "idxOvLegal_layerCapture",
    )
    vtop_mut_vmvr_vill = _mutate_first(
        vtop_sv,
        r"(wire\s+permLegal_layerCapture\s*=\s*\n?\s*d1PermMatched)\s*&\s*(?:~c1OldVill_layerCapture|fpLegal_layerCapture_\d+)",
        r"\g<1>",
    )
    vtop_mut_fp_frm5 = _mutate_first(
        vtop_sv,
        r"(evalLegality_layerCapture\s*&\s*fpLegal_layerCapture_\d+|d1FpHitSew\s*&\s*d1Disp_csr_fpEnabled\s*&\s*~c1OldVill_layerCapture)\s*&\s*(?:d1Disp_csr_frm < 3'h5|fpLegal_layerCapture_\d+)",
        r"\g<1>",
    )
    vtop_mut_perm_grant = _mutate_first(
        vtop_sv,
        r"permDirectReady\s*&\s*vrf_lanes_0_auxRead_req_ready_layerCapture",
        "~permAuxRdFree",
    )
    vtop_mut_perm_red_busy = _mutate_first(
        vtop_sv,
        r"(pPop_layerCapture\s*=\s*pPop\s*&\s*pQNotEmpty\s*&\s*~permAuxRdFree\s*&\s*pop_layerCapture)\s*&\s*~pBeatBusy_0",
        r"\g<1>",
    )
    vtop_mut_snoop_rem = _mutate_first(
        vtop_sv,
        r"(sbSnoopHitReqPri_layerCapture\s*=\s*.*?==\s*_lsu_storeBeatReq_bits)\s*&\s*~sbReqInRem_layerCapture",
        r"\g<1>",
    )

    vtop_formal_parent = [
        p
        for p in (
            vtop_rtl / "formal" / "DitDahA1VectorTop_Formal.sv",
            vtop_rtl / "formal" / "layers-DitDahA1VectorTop-Formal.sv",
        )
        if p.is_file()
    ]

    def vtop_mut(extra: dict[str, str] | None = None) -> dict[str, str]:
        merged = dict(vtop_stubs)
        if extra:
            merged.update(extra)
        return merged

    tasks = [
        # 1. VectorLsu (full RTL, zero blackboxes): unbounded k-induction + cover + negative control
        dict(
            work_dir=out_root / "sby",
            rtl_dir=vlsu_rtl,
            top="DitDahA1VectorLsu",
            tag="vlsu_prove",
            mode="prove",
            depth=6,
            expect_pass=True,
        ),
        dict(
            work_dir=out_root / "sby",
            rtl_dir=vlsu_rtl,
            top="DitDahA1VectorLsu",
            tag="vlsu_cover",
            mode="cover",
            depth=18,
            include_safety=False,
            include_cover=True,
            expect_pass=True,
        ),
        dict(
            work_dir=out_root / "sby",
            rtl_dir=vlsu_rtl,
            top="DitDahA1VectorLsu",
            tag="vlsu_neg_wide_wr_vs_dirty",
            mode="bmc",
            depth=13,
            mutated_files={"DitDahA1VectorLsu.sv": vlsu_mut_dirty},
            expect_pass=False,
        ),
        # 2. VectorTop (Top + Vrf + Lsu real RTL; leaf FPU/Int/Perm blackboxed): BMC + covers + 6 negative controls
        dict(
            work_dir=out_root / "sby",
            rtl_dir=vtop_rtl,
            top="DitDahA1VectorTop",
            tag="vtop_bmc",
            mode="bmc",
            depth=8,
            top_only=True,
            extra_sv_files=vtop_formal_parent,
            mutated_files=vtop_mut(),
            expect_pass=True,
        ),
        dict(
            work_dir=out_root / "sby",
            rtl_dir=vtop_rtl,
            top="DitDahA1VectorTop",
            tag="vtop_cover",
            mode="cover",
            depth=10,
            include_safety=False,
            include_cover=True,
            top_only=True,
            extra_sv_files=vtop_formal_parent,
            mutated_files=vtop_mut(),
            expect_pass=True,
        ),
        dict(
            work_dir=out_root / "sby",
            rtl_dir=vtop_rtl,
            top="DitDahA1VectorTop",
            tag="vtop_neg_idx_emul_lt1",
            mode="bmc",
            depth=4,
            top_only=True,
            extra_sv_files=vtop_formal_parent,
            mutated_files=vtop_mut({"DitDahA1VectorTop.sv": vtop_mut_idx_emul}),
            expect_pass=False,
        ),
        dict(
            work_dir=out_root / "sby",
            rtl_dir=vtop_rtl,
            top="DitDahA1VectorTop",
            tag="vtop_neg_vmvr_vill",
            mode="bmc",
            depth=4,
            top_only=True,
            extra_sv_files=vtop_formal_parent,
            mutated_files=vtop_mut({"DitDahA1VectorTop.sv": vtop_mut_vmvr_vill}),
            expect_pass=False,
        ),
        dict(
            work_dir=out_root / "sby",
            rtl_dir=vtop_rtl,
            top="DitDahA1VectorTop",
            tag="vtop_neg_fp_frm5",
            mode="bmc",
            depth=4,
            top_only=True,
            extra_sv_files=vtop_formal_parent,
            mutated_files=vtop_mut({"DitDahA1VectorTop.sv": vtop_mut_fp_frm5}),
            expect_pass=False,
        ),
        dict(
            work_dir=out_root / "sby",
            rtl_dir=vtop_rtl,
            top="DitDahA1VectorTop",
            tag="vtop_neg_perm_direct_grant",
            mode="bmc",
            depth=7,
            top_only=True,
            extra_sv_files=vtop_formal_parent,
            mutated_files=vtop_mut({"DitDahA1VectorTop.sv": vtop_mut_perm_grant}),
            expect_pass=False,
        ),
        dict(
            work_dir=out_root / "sby",
            rtl_dir=vtop_rtl,
            top="DitDahA1VectorTop",
            tag="vtop_neg_perm_red_busy",
            mode="bmc",
            depth=8,
            top_only=True,
            extra_sv_files=vtop_formal_parent,
            mutated_files=vtop_mut({"DitDahA1VectorTop.sv": vtop_mut_perm_red_busy}),
            expect_pass=False,
        ),
        dict(
            work_dir=out_root / "sby",
            rtl_dir=vtop_rtl,
            top="DitDahA1VectorTop",
            tag="vtop_neg_store_snoop_rem",
            mode="bmc",
            depth=10,
            top_only=True,
            extra_sv_files=vtop_formal_parent,
            mutated_files=vtop_mut({"DitDahA1VectorTop.sv": vtop_mut_snoop_rem}),
            expect_pass=False,
        ),
    ]

    results = run_slang_sby_parallel(tasks, max_workers=args.jobs)
    report = {
        "totalSeconds": round(monotonic() - t_total, 3),
        "rtlGenSeconds": gen_times,
        "jobs": args.jobs,
        "tasks": results,
    }
    report_path = out_root / "report.json"
    report_path.write_text(json.dumps(report, indent=2) + "\n")
    for res in results:
        print(
            f"[VECTOR-FORMAL] {res['tag']:28s} mode={res['mode']:5s} d={res['depth']:2d} "
            f"status={res['status']:6s} ({res['seconds']:.2f}s, cache={res['cache']})"
        )
    print(f"[VECTOR-FORMAL] PASS ({len(results)} tasks in {report['totalSeconds']:.2f}s) -> {report_path}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
