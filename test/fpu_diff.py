# SPDX-FileCopyrightText: 2026 Huang Rui <vowstar@gmail.com>
# SPDX-License-Identifier: MIT
"""Compare complete cycle traces against the BSD arithmetic and SV test oracle.

Run from the repository root with an all-extensions, dual-FMA RTL directory.
The scalar-only mode also accepts an FLEN=32 build with all scalar extensions.
"""

import argparse
from itertools import zip_longest
from pathlib import Path
import subprocess


def compare(a, b):
    requests = []
    errors = 0
    with a.open() as left, b.open() as right:
        for line, (expected, actual) in enumerate(zip_longest(left, right), 1):
            if expected and expected.startswith(("S ", "V ")):
                requests = requests[-7:] + [expected.strip()]
            if expected != actual:
                if errors < 3:
                    print("\n".join(requests))
                    print(f"Trace line {line}, reference {expected!r}, generated {actual!r}")
                errors += 1
    if errors:
        raise SystemExit(f"{errors} trace differences")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--rtl", type=Path, required=True)
    parser.add_argument("--output", type=Path, default=Path("result/fpu-diff"))
    parser.add_argument("--count", type=int, default=128)
    parser.add_argument("--sweep-half", action="store_true",
                        help="Sweep every boxed scalar half and bfloat unary input in all five modes")
    parser.add_argument("--flen", type=int, choices=(32, 64), default=64)
    parser.add_argument("--jobs", type=int, default=1)
    parser.add_argument("--side", choices=("reference", "generated", "both"), default="both")
    parser.add_argument("--units", nargs="+", choices=("scalar", "vector", "stream"),
                        default=["scalar", "vector", "stream"])
    args = parser.parse_args()
    if args.sweep_half:
        args.units = ["scalar"]
        args.count = 1 << 16
    root = Path("rtl")
    library = root / "ieee754"
    args.output.mkdir(parents=True, exist_ok=True)
    for unit in args.units:
        name = "DitDahA1" + dict(scalar="Fpu", vector="VectorFpu", stream="VectorFmaOnly")[unit]
        scalar = unit == "scalar"
        defines = dict(scalar=f"-DSCALAR -DFLEN={args.flen}", vector="", stream="-DSTREAM_ONLY")[unit]
        params = ([f"-GFLEN={args.flen}", "-GZFH=1", "-GZFHMIN=1", "-GZFA=1", "-GZFBFMIN=1"]
                  if scalar else ["-GZVFHMIN=1", "-GZVFH=1", "-GZVFBFMIN=1", "-GZVFBFWMA=1"])
        for side in ("reference", "generated"):
            if args.side not in (side, "both"):
                continue
            obj = args.output / f"{unit}-{side}"
            if side == "reference":
                sources = [root / ("DitDahA1Fpu.sv" if scalar else "DitDahA1VectorFpu.sv"),
                           *sorted(library.rglob("*.v"))]
                options = ["-Wno-WIDTHEXPAND", "-Wno-WIDTHTRUNC", f"-I{library}/RISCV", f"-I{library}"]
            else:
                sources = [args.rtl / f"{name}.sv"]
                if scalar:
                    sources.extend(sorted(args.rtl.glob("DitDahA1Float[0-9]*.sv")))
                options = []
            print(unit, side, flush=True)
            subprocess.run(["verilator", "--cc", "--exe", "--build", "-j", str(args.jobs),
                            "--prefix", "VFloat", "--top-module", name, "--Mdir", str(obj),
                            "-CFLAGS", "-O1 " + defines, *params, *options, *map(str, sources),
                            str(Path(__file__).with_suffix(".cpp").resolve())], check=True)
            with obj.with_suffix(".trace").open("w") as trace:
                subprocess.run([str(obj / "VFloat"), str(args.count), str(int(args.sweep_half))], stdout=trace, check=True)
        if args.side != "reference":
            compare(args.output / f"{unit}-reference.trace", args.output / f"{unit}-generated.trace")
            print(f"{unit} PASS")


if __name__ == "__main__":
    main()
