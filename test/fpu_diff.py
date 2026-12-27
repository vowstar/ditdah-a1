# SPDX-FileCopyrightText: 2026 Huang Rui <vowstar@gmail.com>
# SPDX-License-Identifier: MIT
"""Verify scalar and vector FPU RTL against an independent IEEE-754 golden model.

Run from the repository root with an all-extensions, dual-FMA RTL directory.
The scalar-only mode also accepts an FLEN=32 build with all scalar extensions.
"""

import argparse
from pathlib import Path
import subprocess


def run_negative_controls(binary: Path, unit: str) -> None:
    for mode, label in ((1, "value-bitflip"), (2, "flags-bitflip")):
        proc = subprocess.run(
            [str(binary), "32", "0", str(mode)],
            capture_output=True,
            text=True,
        )
        if proc.returncode == 0:
            raise SystemExit(f"{unit} negative control ({label}) unexpectedly passed")
    print(f"{unit} negative controls PASS", flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--rtl", type=Path, required=True)
    parser.add_argument("--output", type=Path, default=Path("result/fpu-diff"))
    parser.add_argument("--count", type=int, default=128)
    parser.add_argument("--sweep-half", action="store_true",
                        help="Sweep every boxed scalar half and bfloat unary input in all five modes")
    parser.add_argument("--flen", type=int, choices=(32, 64), default=64)
    parser.add_argument("--jobs", type=int, default=1)
    parser.add_argument("--units", nargs="+", choices=("scalar", "vector", "stream"),
                        default=["scalar", "vector", "stream"])
    parser.add_argument("--no-negative-control", action="store_true",
                        help="Skip mutated-output negative control checks")
    args = parser.parse_args()
    if args.sweep_half:
        args.units = ["scalar"]
        args.count = 1 << 16
    test_dir = Path(__file__).resolve().parent
    harness = test_dir / "fpu_diff.cpp"
    args.output.mkdir(parents=True, exist_ok=True)
    for unit in args.units:
        name = "DitDahA1" + dict(scalar="Fpu", vector="VectorFpu", stream="VectorFmaOnly")[unit]
        scalar = unit == "scalar"
        defines = dict(scalar=f"-DSCALAR -DFLEN={args.flen}", vector="", stream="-DSTREAM_ONLY")[unit]
        params = ([f"-GFLEN={args.flen}", "-GZFH=1", "-GZFHMIN=1", "-GZFA=1", "-GZFBFMIN=1"]
                  if scalar else ["-GZVFHMIN=1", "-GZVFH=1", "-GZVFBFMIN=1", "-GZVFBFWMA=1"])
        obj = args.output / f"{unit}-golden"
        sources = [args.rtl / f"{name}.sv"]
        if scalar:
            sources.extend(sorted(args.rtl.glob("DitDahA1Float[0-9]*.sv")))
        print(f"{unit} build", flush=True)
        subprocess.run([
            "verilator", "--cc", "--exe", "--build", "-j", str(args.jobs),
            "--prefix", "VFloat", "--top-module", name, "--Mdir", str(obj),
            "-CFLAGS", f"-O2 -std=c++20 -I{test_dir} {defines}",
            *params, *map(str, sources), str(harness),
        ], check=True)
        binary = obj / "VFloat"
        print(f"{unit} run (count={args.count}, sweep_half={args.sweep_half})", flush=True)
        subprocess.run([str(binary), str(args.count), str(int(args.sweep_half)), "0"], check=True)
        if not args.no_negative_control:
            run_negative_controls(binary, unit)
        print(f"{unit} PASS", flush=True)


if __name__ == "__main__":
    main()
