# SPDX-FileCopyrightText: 2026 Huang Rui <vowstar@gmail.com>
# SPDX-License-Identifier: MIT
"""Preserve named parameter bindings on configuration-specific interfaces."""

from pathlib import Path
import re


def specialize_fpu_ports(directory: Path, params: dict) -> None:
    # CIRCT emits concrete modules. Reject stale bindings instead of silently
    # accepting a configuration different from the generated datapath.
    for name in ("DitDahA1Fpu", "DitDahA1VectorFpu", "DitDahA1VectorFmaOnly"):
        path = directory / f"{name}.sv"
        if not path.exists():
            continue
        scalar = name == "DitDahA1Fpu"
        fields = {"FLEN": params["floatingPointBits"]} if scalar else {}
        extensions = ("Zfa", "Zfhmin", "Zfh", "Zfbfmin") if scalar else (
            "Zvfhmin", "Zvfh", "Zvfbfmin", "Zvfbfwma")
        for ext in extensions:
            enabled = params.get("enable" + ext, False)
            if ext.endswith("fhmin"):
                enabled |= params.get("enable" + ext[:-3], False)
            fields[ext.upper()] = int(enabled)
        bindings = ", ".join(f"{k}={v}" for k, v in fields.items())
        mismatch = " || ".join(f"{k} != {v}" for k, v in fields.items())
        rtl, count = re.subn(rf"module {name}\s*\(", f"module {name} #(parameter {bindings})(", path.read_text())
        if count != 1:
            raise ValueError(f"Missing unique module declaration for {name}")
        end = rtl.index(");", rtl.index(f"module {name} ")) + 2
        # Decoupled emits ready first. Positional users of the floating
        # interfaces expect valid followed by ready in both directions.
        header = rtl[:end]
        for prefix in (("input", "output") if scalar else ("req", "resp")):
            pair = rf"(?m)^( +(?:input|output) +{prefix}_ready,\n)( +(?:input|output) +{prefix}_valid,\n)"
            header, count = re.subn(pair, r"\2\1", header)
            if count != 1:
                raise ValueError(f"Unexpected handshake declaration for {name}.{prefix}")
        check = f'\n  if ({mismatch}) begin : checkConfig\n    initial $error("Regenerate {name} for the requested configuration");\n  end'
        path.write_text(header + check + rtl[end:])
