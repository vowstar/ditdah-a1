# SPDX-FileCopyrightText: 2026 Huang Rui <vowstar@gmail.com>
# SPDX-License-Identifier: MIT
"""Reusable yosys-slang + SBY runner for Formal-layer SVA proofs."""

from concurrent.futures import ThreadPoolExecutor
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
from time import monotonic

sys.path.insert(0, str(Path(__file__).resolve().parent.parent / "scripts"))
from artifact_cache import artifact, cache_key, digest as file_digest, tool as cache_tool


SYNC_RESET_SV = """\
module ditdah_formal_sync_reset(
  input logic clock,
  input logic reset
);
  reg f_init = 1'b1;
  always @(posedge clock) begin
    f_init <= 1'b0;
    if (f_init) assume (reset);
    else assume (!reset);
  end
endmodule
"""

MULTICLOCK_RESET_SV = """\
module ditdah_formal_multiclock_reset(
  input logic clock,
  input logic reset
);
  (* gclk *) reg f_gclk;
  reg f_clk = 1'b0;
  reg [1:0] f_rst = 2'd2;
  always @* begin
    assume (clock == f_clk);
    if (f_rst != 2'd0) assume (reset);
    else assume (!reset);
  end
  always @(posedge f_gclk) begin
    f_clk <= ~f_clk;
    if (f_rst != 2'd0 && f_clk) f_rst <= f_rst - 2'd1;
  end
endmodule
"""


def formal_jobs(default: int = 4) -> int:
    raw = os.environ.get("FORMAL_JOBS", str(default))
    try:
        return max(1, min(8, int(raw)))
    except ValueError:
        return default


def _read_list(path: Path) -> list[str]:
    if not path.is_file():
        return []
    return [line.strip() for line in path.read_text().splitlines() if line.strip()]


def collect_formal_sources(
    rtl_dir: Path,
    top: str,
    *,
    include_safety: bool = True,
    include_assume: bool = True,
    include_cover: bool = False,
    top_assume_only: bool = False,
    top_only: bool = False,
) -> tuple[list[Path], list[Path]]:
    """Return (rtl_files, formal_files) from separated build-ditdah-a1 outputs."""
    rtl_files = [rtl_dir / name for name in _read_list(rtl_dir / "filelist.f")]
    formal_dir = rtl_dir / "formal"
    selected: list[str] = []
    def filter_top(names: list[str]) -> list[str]:
        return [n for n in names if n.startswith(f"{top}_") or n.startswith(f"layers-{top}-")]
    if include_safety:
        safety = _read_list(formal_dir / "safety.f")
        selected.extend(filter_top(safety) if top_only else safety)
    if include_assume:
        assumes = _read_list(formal_dir / "assume.f")
        if top_assume_only or top_only:
            assumes = filter_top(assumes)
        selected.extend(assumes)
    if include_cover:
        covers = _read_list(formal_dir / "cover.f")
        selected.extend(filter_top(covers) if top_only else covers)
    seen: set[str] = set()
    formal_files: list[Path] = []
    for name in selected:
        if name not in seen:
            seen.add(name)
            formal_files.append(formal_dir / name)
    return rtl_files, formal_files


def run_slang_sby_task(
    *,
    work_dir: Path,
    rtl_dir: Path,
    top: str,
    tag: str,
    mode: str,
    depth: int,
    expect_pass: bool = True,
    engine: str = "smtbmc bitwuzla",
    include_safety: bool = True,
    include_assume: bool = True,
    include_cover: bool = False,
    top_assume_only: bool = False,
    top_only: bool = False,
    rtl_files_override: list[Path] | None = None,
    mutated_files: dict[str, str] | None = None,
    extra_sv_files: list[Path] | None = None,
    reset_signal: str = "reset",
    clock_signal: str = "clock",
    multiclock: bool = False,
    extra_slang_flags: list[str] | None = None,
    extra_script_lines: list[str] | None = None,
    vcd: bool = False,
) -> dict:
    """Run one SBY task using yosys-slang over separated RTL + Formal-layer files."""
    t0 = monotonic()
    task_root = work_dir / f"slang_{tag}"
    task_root.mkdir(parents=True, exist_ok=True)
    rtl_files, formal_files = collect_formal_sources(
        rtl_dir,
        top,
        include_safety=include_safety,
        include_assume=include_assume,
        include_cover=include_cover,
        top_assume_only=top_assume_only,
        top_only=top_only,
    )
    if rtl_files_override is not None:
        rtl_files = list(rtl_files_override)
    formal_dir = rtl_dir / "formal"
    staged_rtl: list[Path] = []
    mutated_files = mutated_files or {}
    for src in rtl_files:
        if src.name in mutated_files:
            dst = task_root / src.name
            dst.write_text(mutated_files[src.name])
            staged_rtl.append(dst)
        else:
            staged_rtl.append(src)

    # Child layers can reference shared captures through the parent bind.
    # Retain the top bind while filtering out submodule includes below.
    if top_only:
        for name in (f"{top}_Formal.sv", f"layers-{top}-Formal.sv"):
            parent = formal_dir / name
            if parent.is_file() and parent not in formal_files:
                formal_files.append(parent)
    staged_formal: list[Path] = []
    for src in formal_files:
        if top_only and src.name.startswith(f"layers-{top}-"):
            filtered = "\n".join(
                line for line in src.read_text().splitlines()
                if not line.lstrip().startswith("`include ")
            ) + "\n"
            dst = task_root / src.name
            dst.write_text(filtered)
            staged_formal.append(dst)
        else:
            staged_formal.append(src)

    # Avoid compiling a submodule layer header as a separate unit when a parent
    # layer file already `include`s it (otherwise slang elaborates duplicate bind).
    included_layers: set[str] = set()
    for src in staged_formal:
        if src.name.startswith("layers-"):
            for m in re.finditer(r'`include\s+"([^"]+)"', src.read_text()):
                included_layers.add(m.group(1))
    top_formal = [src for src in staged_formal if src.name not in included_layers]
    extra_layer_headers = [src for src in staged_formal if src.name in included_layers]

    reset_sv = task_root / "ditdah_formal_sync_reset.sv"
    if multiclock:
        reset_bind = (
            MULTICLOCK_RESET_SV
            + f"bind {top} ditdah_formal_multiclock_reset u_ditdah_formal_multiclock_reset "
            + f"(.clock({clock_signal}), .reset({reset_signal}));\n"
        )
    else:
        reset_bind = (
            SYNC_RESET_SV
            + f"bind {top} ditdah_formal_sync_reset u_ditdah_formal_sync_reset "
            + f"(.clock({clock_signal}), .reset({reset_signal}));\n"
        )
    reset_sv.write_text(reset_bind)

    all_inputs: list[Path] = [*staged_rtl, *top_formal, reset_sv]
    if extra_sv_files:
        all_inputs.extend(extra_sv_files)

    # Also copy parent Formal include headers (layers-*-Formal.sv) into SBY src dir.
    header_files = sorted(formal_dir.glob("layers-*-Formal.sv")) if formal_dir.is_dir() else []
    staged_names = {src.name for src in staged_formal}
    header_files = [src for src in header_files if src.name not in staged_names]
    sby_files = list(dict.fromkeys([*all_inputs, *extra_layer_headers, *header_files]))

    slang_flags = [
        "--top", top,
        "-I", ".",
        *(extra_slang_flags or []),
    ]
    slang_inputs = " ".join(p.name for p in all_inputs)
    script_lines = [
        f"read_slang {' '.join(slang_flags)} {slang_inputs}",
        f"prep -top {top}",
    ]
    if mode in ("bmc", "prove") and not include_cover:
        script_lines.append("chformal -cover -remove")
    if extra_script_lines:
        script_lines.extend(extra_script_lines)

    options_lines = [
        f"mode {mode}",
        f"depth {depth}",
    ]
    if multiclock:
        options_lines.append("multiclock on")
    if not vcd:
        options_lines.append("vcd off")

    sby_path = task_root / f"{tag}.sby"
    sby_text = (
        "[options]\n"
        + "\n".join(options_lines)
        + "\n\n[engines]\n"
        + f"{engine}\n"
        + "\n[script]\n"
        + "\n".join(script_lines)
        + "\n\n[files]\n"
        + "\n".join(str(p.resolve()) for p in sby_files)
        + "\n"
    )
    sby_path.write_text(sby_text)
    sby_cmd = ["sby", "-f"]
    yosys_bin = shutil.which("yosys")
    if yosys_bin:
        sby_cmd.extend(["--yosys", yosys_bin])
    sby_cmd.append(str(sby_path.resolve()))

    solver_bin = engine.split()[-1] if engine.startswith("smtbmc ") else engine.split()[0]
    tools_fp = {
        "yosys": cache_tool("yosys", "-V"),
        "sby": cache_tool("sby", "--version"),
        "solver": cache_tool(solver_bin, "--version") if shutil.which(solver_bin) else [solver_bin],
    }
    key = cache_key(
        "formal-slang",
        top=top,
        mode=mode,
        depth=depth,
        engine=engine,
        expect_pass=expect_pass,
        options=options_lines,
        script=script_lines,
        files=[(p.name, file_digest(p)) for p in sby_files],
        tools=tools_fp,
    )
    cached_meta: dict = {}

    def build_proof(payload: Path) -> None:
        run_start = monotonic()
        proc = subprocess.run(
            sby_cmd,
            cwd=task_root,
            capture_output=True,
            text=True,
        )
        run_elapsed = round(monotonic() - run_start, 2)
        status_path = task_root / tag / "status"
        status_word = status_path.read_text().split()[0] if status_path.is_file() else "ERROR"
        if expect_pass:
            if proc.returncode != 0 or status_word != "PASS":
                raise AssertionError(
                    f"SBY {tag} ({mode} d={depth}) failed (rc={proc.returncode}, status={status_word}) "
                    f"in {run_elapsed}s:\n{proc.stdout[-2500:]}\n{proc.stderr[-1000:]}"
                )
        else:
            traces = sorted((task_root / tag / "engine_0").glob("trace*.yw"))
            if proc.returncode != 2 or status_word != "FAIL" or not traces:
                raise AssertionError(
                    f"Negative control {tag} did not produce counterexample "
                    f"(rc={proc.returncode}, status={status_word}, traces={len(traces)}) "
                    f"in {run_elapsed}s:\n{proc.stdout[-2000:]}\n{proc.stderr[-1000:]}"
                )
        phases = {"base": 0, "prep": 0, "model": 0, "solve": 0}
        prev_ts: int | None = None
        for line in proc.stdout.splitlines():
            m = re.match(r"SBY\s+(\d+):(\d+):(\d+)\s+\[.*?\]\s+(base|engine_0):", line)
            if not m:
                continue
            ts = int(m.group(1)) * 3600 + int(m.group(2)) * 60 + int(m.group(3))
            if prev_ts is not None:
                delta = (ts - prev_ts) % 86400
                if m.group(4) == "base":
                    phases["base"] += delta
                else:
                    phases["solve"] += delta
            prev_ts = ts
        meta = {
            "status": "PASS" if expect_pass else "CAUGHT",
            "solver_status": status_word,
            "uncachedSeconds": run_elapsed,
            "phases": phases,
        }
        (payload / "report.json").write_text(json.dumps(meta, indent=2) + "\n")

    def install_proof(payload: Path, _receipt: dict) -> None:
        cached_meta.update(json.loads((payload / "report.json").read_text()))

    cache_res = artifact("formal-slang", key, build_proof, lambda _p: ["report.json"], install_proof)
    elapsed = round(monotonic() - t0, 2)
    return {
        "tag": tag,
        "mode": mode,
        "depth": depth,
        "engine": engine,
        "status": cached_meta["status"],
        "solver_status": cached_meta["solver_status"],
        "seconds": elapsed,
        "uncachedSeconds": cached_meta["uncachedSeconds"],
        "phases": cached_meta["phases"],
        "cache": cache_res["cache"],
    }


def run_slang_sby_parallel(tasks: list[dict], max_workers: int | None = None) -> list[dict]:
    """Execute independent SBY tasks in parallel up to FORMAL_JOBS."""
    workers = max_workers or min(formal_jobs(), max(1, len(tasks)))
    if workers <= 1 or len(tasks) <= 1:
        return [run_slang_sby_task(**spec) for spec in tasks]
    with ThreadPoolExecutor(max_workers=workers) as pool:
        futs = [pool.submit(run_slang_sby_task, **spec) for spec in tasks]
        return [f.result() for f in futs]
