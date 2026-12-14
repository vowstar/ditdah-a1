#!/usr/bin/env python3
# SPDX-FileCopyrightText: 2026 Huang Rui <vowstar@gmail.com>
# SPDX-License-Identifier: MIT
"""Build DitDah-A1 FPGA + UART SoC via Syntheke negotiate -> Elaborator -> firld -> firtool."""

from __future__ import annotations

import argparse
import json
from pathlib import Path
import re
import shutil
import subprocess

REPO_ROOT = Path(__file__).resolve().parent.parent


def bundle_fpu_verilog(sv_dir: Path, cpu_params: dict) -> None:
    need_scalar = bool(cpu_params.get("floatingPointBits", 0)) and (sv_dir / "DitDahA1Backend.sv").is_file()
    need_vector = bool(cpu_params.get("enableVector", False)) and (
        (sv_dir / "DitDahA1VectorFp.sv").is_file()
        or (sv_dir / "DitDahA1VectorTop.sv").is_file()
        or (sv_dir / "DitDahA1Backend.sv").is_file()
    )
    if not (need_scalar or need_vector):
        return
    library = REPO_ROOT / "rtl/ieee754"

    def inline(path: Path) -> str:
        def header(match: re.Match[str]) -> str:
            inc = next((folder / match[1] for folder in (library / "RISCV", library) if (folder / match[1]).is_file()), None)
            if inc is None:
                raise FileNotFoundError(f"Missing arithmetic header {match[1]}")
            return inline(inc)

        return re.sub(r'`include "([^"]+)"', header, path.read_text())

    if need_scalar:
        (sv_dir / "DitDahA1Fpu.sv").write_bytes((REPO_ROOT / "rtl/DitDahA1Fpu.sv").read_bytes())
    if need_vector:
        (sv_dir / "DitDahA1VectorFpu.sv").write_bytes((REPO_ROOT / "rtl/DitDahA1VectorFpu.sv").read_bytes())
    (sv_dir / "DitDahA1FloatLibrary.sv").write_text("\n".join(inline(p) for p in sorted(library.rglob("*.v"))))


def build_syntheke_fpga(
    output: Path,
    profile: str = "1h-sim",
    config: Path | None = None,
    clock_hz: int | None = None,
    baud: int = 115_200,
    ram_bytes: int | None = None,
    formal_layers: bool = False,
    chi: bool = False,
    chi_topology: str | None = None,
    chi_stages: int | None = None,
    chi_lcredit: int | None = None,
) -> Path:
    output = output.resolve()
    output.mkdir(parents=True, exist_ok=True)
    mlir_root = output / "mlirbc"
    if mlir_root.exists():
        shutil.rmtree(mlir_root)

    cmd = [
        "syntheke-ditdah-a1-fpga",
        "--profile", profile,
        "--baud", str(baud),
        "--mode", "elaborate",
        "--output", str(output),
    ]
    if clock_hz is not None:
        cmd += ["--clock-hz", str(clock_hz)]
    if config is not None:
        cmd += ["--config", str(config.resolve())]
    if ram_bytes is not None:
        cmd += ["--ram-bytes", str(ram_bytes)]
    if formal_layers:
        cmd += ["--formal-layers"]
    if chi:
        cmd += ["--chi"]
    if chi_topology is not None:
        cmd += ["--chi-topology", chi_topology]
    if chi_stages is not None:
        cmd += ["--chi-stages", str(chi_stages)]
    if chi_lcredit is not None:
        cmd += ["--chi-lcredit", str(chi_lcredit)]

    subprocess.run(cmd, check=True)

    metadata_path = mlir_root / "metadata.json"
    if not metadata_path.is_file():
        raise FileNotFoundError(f"Missing Syntheke metadata: {metadata_path}")
    units = json.loads(metadata_path.read_text())
    if not units:
        raise RuntimeError("Syntheke metadata.json has no elaboration units")

    mlir_files: list[str] = []
    seen: set[Path] = set()
    for unit in units:
        circuit = unit["circuit"]
        for fname in unit["files"]:
            fpath = (mlir_root / circuit / fname).resolve()
            if fpath not in seen:
                seen.add(fpath)
                mlir_files.append(str(fpath))

    top_circuit = units[-1]["circuit"]
    linked = output / f"{top_circuit}.linked.mlirbc"
    subprocess.run(
        ["firld", *mlir_files, "--base-circuit", top_circuit, "--no-mangle", "--emit-bytecode", "-o", str(linked)],
        check=True,
    )

    sv_dir = output / "sv"
    if sv_dir.exists():
        shutil.rmtree(sv_dir)
    sv_dir.mkdir(parents=True)

    lowering_opts = "noAlwaysComb,disallowLocalVariables,locationInfoStyle=none"
    if formal_layers:
        lowering_opts += ",verifLabels"
    firtool_cmd = [
        "firtool",
        str(linked),
        "--split-verilog",
        "-disable-all-randomization",
        f"--lowering-options={lowering_opts}",
    ]
    if formal_layers:
        firtool_cmd.append("--verification-flavor=sva")
    firtool_cmd += ["-o", str(sv_dir)]
    subprocess.run(firtool_cmd, check=True)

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
        for sub, suffix in (("safety.f", "Safety"), ("assume.f", "Assume"), ("cover.f", "Cover"), ("liveness.f", "Liveness")):
            matched = [n for n in formal_files if f"Formal-{suffix}" in n or f"Formal_{suffix}" in n]
            (formal_dir / sub).write_text("\n".join(matched) + ("\n" if matched else ""))

    spec = json.loads((output / "syntheke_spec.json").read_text())
    bundle_fpu_verilog(sv_dir, spec["cpuParameter"])

    sv_files = sorted(p.name for p in sv_dir.glob("*.sv"))
    if f"{top_circuit}.sv" not in sv_files:
        raise RuntimeError(f"Expected top SV {top_circuit}.sv not found in {sv_dir}")
    (sv_dir / "filelist.f").write_text("\n".join(sv_files) + "\n")
    shutil.copy2(output / "syntheke_spec.json", sv_dir / "syntheke_spec.json")
    shutil.copy2(metadata_path, sv_dir / "metadata.json")
    return sv_dir


def main() -> int:
    parser = argparse.ArgumentParser(description="Elaborate and lower DitDah-A1 Syntheke FPGA+UART SoC.")
    parser.add_argument(
        "--profile",
        choices=["1h-sim", "1h-stress-sim", "2h-stress-sim", "4h-rvv-vu13p", "4h-rvv-stress-vu13p", "4h-vu13p", "16h-vu13p"],
        default="1h-sim",
    )
    parser.add_argument("--config", type=Path)
    parser.add_argument("--clock-hz", type=int, default=None)
    parser.add_argument("--baud", type=int, default=115_200)
    parser.add_argument("--ram-bytes", type=lambda x: int(x, 0), default=None)
    parser.add_argument("--formal-layers", action="store_true")
    parser.add_argument("--chi", action="store_true")
    parser.add_argument("--chi-topology", choices=["Crossbar", "Ring"], default=None)
    parser.add_argument("--chi-stages", type=int, default=None)
    parser.add_argument("--chi-lcredit", type=int, default=None)
    parser.add_argument("--output", type=Path, default=Path("result/syntheke-fpga"))
    args = parser.parse_args()

    sv_dir = build_syntheke_fpga(
        output=args.output,
        profile=args.profile,
        config=args.config,
        clock_hz=args.clock_hz,
        baud=args.baud,
        ram_bytes=args.ram_bytes,
        formal_layers=args.formal_layers,
        chi=args.chi,
        chi_topology=args.chi_topology,
        chi_stages=args.chi_stages,
        chi_lcredit=args.chi_lcredit,
    )
    print(f"Built Syntheke FPGA+UART RTL -> {sv_dir}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
