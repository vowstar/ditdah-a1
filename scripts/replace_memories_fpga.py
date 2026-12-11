#!/usr/bin/env python3
# SPDX-FileCopyrightText: 2026 Huang Rui <vowstar@gmail.com>
# SPDX-License-Identifier: MIT
"""Replace CIRCT behavioral StorageArray modules with FPGA-safe READ_FIRST wrappers."""

from __future__ import annotations

import argparse
import json
from pathlib import Path
import re
import shutil

SDP_RE = re.compile(
    r"reg\s+(?P<width>\[[0-9]+:0\]\s+)?Memory(?P<depth>\[0:[0-9]+\]);\s+"
    r"reg\s+_R0_en_d0;\s+"
    r"reg\s+(?:\[[0-9]+:0\]\s+)?_R0_addr_d0;\s+"
    r"always @\(posedge R0_clk\) begin\s+"
    r"_R0_en_d0 <= R0_en;\s+"
    r"_R0_addr_d0 <= R0_addr;\s+"
    r"end[^\n]*\n\s+"
    r"always @\(posedge W0_clk\) begin\s+"
    r"if \(W0_en\)\s+"
    r"Memory\[W0_addr\] <= W0_data;\s+"
    r"end[^\n]*\n\s+"
    r"assign R0_data = _R0_en_d0 \? Memory\[_R0_addr_d0\] : [0-9]+'bx;",
    re.MULTILINE,
)

SP_RE = re.compile(
    r"reg\s+(?P<width>\[[0-9]+:0\]\s+)?Memory(?P<depth>\[0:[0-9]+\]);\s+"
    r"reg\s+(?:\[[0-9]+:0\]\s+)?_RW0_raddr_d0;\s+"
    r"reg\s+_RW0_ren_d0;\s+"
    r"reg\s+_RW0_rmode_d0;\s+"
    r"always @\(posedge RW0_clk\) begin\s+"
    r"_RW0_raddr_d0 <= RW0_addr;\s+"
    r"_RW0_ren_d0 <= RW0_en;\s+"
    r"_RW0_rmode_d0 <= RW0_wmode;\s+"
    r"if \(RW0_en & RW0_wmode\)\s+"
    r"Memory\[RW0_addr\] <= RW0_wdata;\s+"
    r"end[^\n]*\n\s+"
    r"assign RW0_rdata = _RW0_ren_d0 & ~_RW0_rmode_d0 \? Memory\[_RW0_raddr_d0\] : [0-9]+'bx;",
    re.MULTILINE,
)

UNPATCHED_X_RE = re.compile(r"Memory\s*\[_(?:R0_addr|RW0_raddr)_d0\]\s*:\s*(?:[0-9]*'bx|'x)\s*;")
RAW_MEMORY_ARRAY_RE = re.compile(r"(?m)^\s*reg\s+(?:\[[0-9]+:0\]\s+)?Memory\s*\[0:[0-9]+\]\s*;")


def _parse_depth(depth_range: str) -> int:
    m = re.fullmatch(r"\[0:([0-9]+)\]", depth_range)
    if not m:
        raise ValueError(f"Unexpected depth range: {depth_range}")
    return int(m.group(1)) + 1


def _choose_style(filename: str, depth: int, shallow_limit: int, l2_l3_style: str) -> str:
    if depth <= shallow_limit:
        return "distributed"
    if Path(filename).name.startswith(("l2Data_w", "l3Data_w")):
        return l2_l3_style
    return "block"


def _common_clock_modules(files: list[Path]) -> set[str]:
    """Accept only direct, identical clock nets on every generated SDP instance."""
    verified: set[str] = set()
    rejected: set[str] = set()
    for path in files:
        if path.suffix != ".sv":
            continue
        text = path.read_text()
        if "l2Data_w" not in text and "l3Data_w" not in text:
            continue
        text = re.sub(r'//[^\n]*|/\*.*?\*/|"(?:\\.|[^"\\])*"', " ", text, flags=re.S)
        text = re.sub(r"\bmodule\s+l[23]Data_w[\w$]*\b", "", text)
        for ref in re.finditer(r"\bl[23]Data_w[\w$]*\b", text):
            name = ref.group()
            end = text.find(";", ref.end())
            body = text[ref.end():end] if end != -1 else ""
            if not re.fullmatch(r"\s+[\w$]+\s*\(.*\)\s*", body, re.S) or re.search(
                r"\)\s*,\s*[\w$]+\s*\(", body
            ):
                rejected.add(name)
                continue
            clocks = re.findall(r"\.(?:R0|W0)_clk\s*\(\s*([a-zA-Z_][\w$]*)\s*\)", body)
            if (
                len(clocks) == 2
                and clocks[0] == clocks[1]
                and body.count(".R0_clk") == body.count(".W0_clk") == 1
            ):
                verified.add(name)
            else:
                rejected.add(name)
    return verified - rejected


def replace_file(
    text: str, filename: str, shallow_limit: int, l2_l3_style: str, *, common_clock_modules: set[str] | None = None
) -> tuple[str, dict | None]:
    m = SDP_RE.search(text)
    if m:
        width = (m.group("width") or "").strip()
        w_decl = f"{width} " if width else ""
        depth_rng = m.group("depth")
        depth = _parse_depth(depth_rng)
        style = _choose_style(filename, depth, shallow_limit, l2_l3_style)
        if style == "ultra":
            modules = re.findall(r"(?m)^\s*module\s+([\w$]+)", text)
            if len(modules) != 1 or not common_clock_modules or modules[0] not in common_clock_modules:
                raise ValueError(f"UltraRAM SDP requires verified common R0_clk and W0_clk in {filename}")
            attr = 'ram_style = "ultra"'
            repl = (
                f"(* {attr} *) reg {w_decl}Memory{depth_rng};\n"
                f"  reg {w_decl}_R0_data_q;\n"
                f"  always @(posedge R0_clk) begin\n"
                f"    if (R0_en)\n"
                f"      _R0_data_q <= Memory[R0_addr];\n"
                f"    if (W0_en)\n"
                f"      Memory[W0_addr] <= W0_data;\n"
                f"  end\n"
                f"  assign R0_data = _R0_data_q;"
            )
        else:
            attr = f'ram_style = "{style}", rw_addr_collision = "yes"'
            repl = (
                f"(* {attr} *) reg {w_decl}Memory{depth_rng};\n"
                f"  reg {w_decl}_R0_data_q;\n"
                f"  always @(posedge R0_clk) begin\n"
                f"    if (R0_en)\n"
                f"      _R0_data_q <= Memory[R0_addr];\n"
                f"  end\n"
                f"  always @(posedge W0_clk) begin\n"
                f"    if (W0_en)\n"
                f"      Memory[W0_addr] <= W0_data;\n"
                f"  end\n"
                f"  assign R0_data = _R0_data_q;"
            )
        out = text[: m.start()] + repl + text[m.end() :]
        if UNPATCHED_X_RE.search(out) or RAW_MEMORY_ARRAY_RE.search(out):
            raise ValueError(f"Residual behavioral StorageArray in {filename}")
        return out, {"file": filename, "kind": "sdp", "depth": depth, "style": style}

    m = SP_RE.search(text)
    if m:
        width = (m.group("width") or "").strip()
        w_decl = f"{width} " if width else ""
        depth_rng = m.group("depth")
        depth = _parse_depth(depth_rng)
        style = _choose_style(filename, depth, shallow_limit, l2_l3_style)
        attr = f'ram_style = "{style}", rw_addr_collision = "yes"'
        repl = (
            f"(* {attr} *) reg {w_decl}Memory{depth_rng};\n"
            f"  reg {w_decl}_RW0_rdata_q;\n"
            f"  always @(posedge RW0_clk) begin\n"
            f"    if (RW0_en) begin\n"
            f"      if (RW0_wmode)\n"
            f"        Memory[RW0_addr] <= RW0_wdata;\n"
            f"      _RW0_rdata_q <= Memory[RW0_addr];\n"
            f"    end\n"
            f"  end\n"
            f"  assign RW0_rdata = _RW0_rdata_q;"
        )
        out = text[: m.start()] + repl + text[m.end() :]
        if UNPATCHED_X_RE.search(out) or RAW_MEMORY_ARRAY_RE.search(out):
            raise ValueError(f"Residual behavioral StorageArray in {filename}")
        return out, {"file": filename, "kind": "sp", "depth": depth, "style": style}

    if UNPATCHED_X_RE.search(text):
        raise ValueError(f"Unrecognized behavioral StorageArray in {filename}")
    if RAW_MEMORY_ARRAY_RE.search(text):
        raise ValueError(f"Unannotated StorageArray reg Memory[...] in {filename}")
    return text, None


def main() -> int:
    parser = argparse.ArgumentParser(description="Replace CIRCT StorageArray modules for FPGA synthesis.")
    parser.add_argument("--input", type=Path, required=True, help="Input RTL directory containing filelist.f")
    parser.add_argument("--output", type=Path, required=True, help="Output FPGA-ready RTL directory")
    parser.add_argument("--shallow-limit", type=int, default=32, help="Depth threshold for distributed RAM")
    parser.add_argument("--l2-l3-style", choices=["block", "ultra", "auto"], default="block")
    args = parser.parse_args()

    src_dir = args.input.resolve()
    dst_dir = args.output.resolve()
    fl_path = src_dir / "filelist.f"
    if not fl_path.is_file():
        raise ValueError(f"Missing {fl_path}")
    dst_dir.mkdir(parents=True, exist_ok=True)

    kept_entries: list[str] = []
    replaced: list[dict] = []
    for raw in fl_path.read_text().splitlines():
        entry = raw.strip()
        if not entry or entry.startswith(("layers-", "ref_")) or entry.endswith("_DV.sv"):
            continue
        kept_entries.append(entry)

    common = None
    if args.l2_l3_style == "ultra":
        common = _common_clock_modules([src_dir / entry for entry in kept_entries])
    for entry in kept_entries:
        src_file = src_dir / entry
        dst_file = dst_dir / entry
        dst_file.parent.mkdir(parents=True, exist_ok=True)
        if src_file.suffix == ".sv":
            text = src_file.read_text()
            new_text, meta = replace_file(
                text, entry, args.shallow_limit, args.l2_l3_style, common_clock_modules=common
            )
            dst_file.write_text(new_text)
            if meta is not None:
                replaced.append(meta)
        else:
            shutil.copy2(src_file, dst_file)

    config = src_dir / "ditdah_a1_config.json"
    if config.is_file():
        shutil.copy2(config, dst_dir / config.name)
    (dst_dir / "filelist.f").write_text("\n".join(kept_entries) + "\n")
    manifest = {
        "inputDir": str(src_dir),
        "totalFiles": len(kept_entries),
        "replacedCount": len(replaced),
        "shallowLimit": args.shallow_limit,
        "l2L3Style": args.l2_l3_style,
        "replaced": replaced,
    }
    (dst_dir / "fpga_memory_manifest.json").write_text(json.dumps(manifest, indent=2) + "\n")
    print(f"Replaced {len(replaced)}/{len(kept_entries)} StorageArray modules -> {dst_dir}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
