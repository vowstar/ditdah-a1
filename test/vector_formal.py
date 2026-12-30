# SPDX-FileCopyrightText: 2026 Huang Rui <vowstar@gmail.com>
# SPDX-License-Identifier: MIT
"""Targeted formal verification for RVV Zvkt, VRF, CSR, LSU, and interrupt retirement."""

from __future__ import annotations

import argparse
from functools import partial
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile
from time import monotonic, perf_counter
from typing import Any

from dag_runner import Task, schedule, worker_limit
from formal_slang import run_slang_sby_task
from artifact_cache import artifact, cache_key, digest as file_digest, tool as cache_tool


# Complete Zvkt DIEL inventory (165 base opcodes, zero overlap with exempt opcodes):
#   - VectorInt (139 opcodes -> 41 internal op IDs):
#       ALU/shifts(25): 0..8
#       Carry/borrow(15): 11..14
#       Compare(20): 15..19
#       Merge/mv(6): 20..21
#       Ext(6): 22..24
#       Widening add/sub(16): 25..28
#       Narrowing shift(6): 29..30
#       Mul/MAC(29): 39..50
#       Zvbb(16): 53..62
#   - VectorPerm (24 opcodes -> 24 internal op IDs):
#       Mask logical(8): 0..7
#       Scalar/whole-reg moves(6): 15..20
#       Slides(6): 21..26 (rs1 exempt on 21, 23)
#       Gathers(4): 27..30 (rs1/vs1 index exempt on 27, 28, 30)
#   - VectorFp slide1 (2 opcodes in VectorTop):
#       vfslide1up.vf (funct6=0x0e, funct3=5), vfslide1down.vf (funct6=0x0f, funct3=5)
INT_DIEL_OP_IDS = (
    list(range(0, 9))
    + list(range(11, 31))
    + list(range(39, 51))
    + list(range(53, 63))
)
INT_DIEL_ARCH_COUNT = 139

PERM_DIEL_OP_IDS = list(range(0, 8)) + list(range(15, 31))
PERM_DIEL_ARCH_COUNT = 24
FP_SLIDE_DIEL_ARCH_COUNT = 2
TOTAL_DIEL_ARCH_COUNT = INT_DIEL_ARCH_COUNT + PERM_DIEL_ARCH_COUNT + FP_SLIDE_DIEL_ARCH_COUNT


_TOOL_FINGERPRINTS: dict[str, Any] | None = None

DEFAULT_ESTIMATES: dict[str, float] = {
    "native_lsu_prove": 240.0,
    "zvkt_perm_gather_bmc": 155.0,
    "zvkt_perm_slide_bmc": 110.0,
    "zvkt_fpslide_prove": 90.0,
    "DitDahA1DataCache_prove": 60.0,
    "zvkt_perm_fixed_prove": 50.0,
    "zvkt_perm_cover": 40.0,
    "native_rtl_build": 35.0,
    "vector_irq_rtl_build": 30.0,
    "zvkt_perm_slide_prove": 25.0,
    "vector_irq_prove": 25.0,
    "lsu_prove": 20.0,
    "zvkt_fpslide_cover": 20.0,
    "csr_prove": 15.0,
    "vrf_prove": 15.0,
    "DitDahA1Coherence_prove": 15.0,
}


def tool_fingerprints() -> dict[str, Any]:
    global _TOOL_FINGERPRINTS
    if _TOOL_FINGERPRINTS is None:
        tools: dict[str, Any] = {
            "yosys": cache_tool("yosys", "-V"),
            "sby": cache_tool("sby", "--version"),
            "z3": cache_tool("z3", "--version"),
        }
        if shutil.which("bitwuzla"):
            tools["bitwuzla"] = cache_tool("bitwuzla", "--version")
        if shutil.which("yosys-abc"):
            tools["yosys-abc"] = cache_tool("yosys-abc")
        _TOOL_FINGERPRINTS = tools
    return _TOOL_FINGERPRINTS


def formal_workers(jobs: int | None) -> int:
    slots = os.environ.get("DITDAH_PARALLEL_SLOTS")
    if jobs is None:
        requested = int(slots) if slots else min(os.cpu_count() or 1, 8)
    elif jobs == 1 and slots and int(slots) > 1:
        requested = int(slots)
    else:
        requested = jobs
    return worker_limit(requested, 2)


def critical_path_estimates(tasks: dict[str, Task]) -> dict[str, Task]:
    children: dict[str, list[str]] = {name: [] for name in tasks}
    for name, task in tasks.items():
        for parent in task.parents:
            if parent in children:
                children[parent].append(name)
    memo: dict[str, float] = {}
    visiting: set[str] = set()

    def weight(name: str) -> float:
        if name in memo:
            return memo[name]
        if name in visiting:
            return tasks[name].estimate
        visiting.add(name)
        total = tasks[name].estimate + max((weight(child) for child in children[name]), default=0.0)
        visiting.remove(name)
        memo[name] = total
        return total

    return {name: Task(task.run, task.parents, weight(name)) for name, task in tasks.items()}


def sby_phase_timing(log_text: str) -> dict[str, int]:
    events = [
        (int(h) * 3600 + int(m) * 60 + int(s), msg)
        for h, m, s, msg in re.findall(r"^SBY\s+(\d+):(\d+):(\d+)\s+\[[^\]]+\]\s+(.*)$", log_text, re.M)
    ]
    if not events:
        return {"base": 0, "prep": 0, "model": 0, "solve": 0}
    origin = events[0][0]
    offset = lambda t: t - origin if t >= origin else t + 86400 - origin
    starts: dict[str, int] = {}
    ends: dict[str, int] = {}
    solve_start: int | None = None
    solve_end: int | None = None
    for stamp, message in events:
        mark = offset(stamp)
        started = re.match(r"^(base|prep|smt2|smt2_syn|aig|btor): starting process", message)
        if started:
            starts[started.group(1)] = mark
        finished = re.match(r"^(base|prep|smt2|smt2_syn|aig|btor): finished", message)
        if finished:
            ends[finished.group(1)] = mark
        if re.match(r"^engine_0(?:\.\w+)?: starting process", message) and solve_start is None:
            solve_start = mark
        if re.match(r"^engine_0(?:\.\w+)?: (?:finished|terminating)", message):
            solve_end = mark
    span = lambda phase: max(0, ends[phase] - starts[phase]) if phase in starts and phase in ends else 0
    return {
        "base": span("base"),
        "prep": span("prep"),
        "model": sum(span(phase) for phase in ("smt2", "smt2_syn", "aig", "btor")),
        "solve": max(0, solve_end - solve_start) if solve_start is not None and solve_end is not None else 0,
    }


def run_sby(
    work_dir: Path,
    task_name: str,
    top: str,
    mode: str,
    depth: int,
    sv_files: list[Path],
    wrapper_sv: str,
    expect_pass: bool = True,
    timeout: int = 180,
    failed_assertion: str | None = None,
    engine_override: str | None = None,
) -> dict[str, Any]:
    task_dir = work_dir / task_name
    if task_dir.exists():
        shutil.rmtree(task_dir)
    task_dir.mkdir(parents=True, exist_ok=True)

    wrapper_path = task_dir / f"{top}.sv"
    wrapper_path.write_text(wrapper_sv)

    local_svs: list[Path] = []
    for p in sv_files:
        dst = task_dir / p.name
        txt = p.read_text()
        # Yosys read_verilog -sv rejects assignment-pattern tick on packed 2D wire literals
        txt = re.sub(r"=\s*'\{", "= {", txt)
        dst.write_text(txt)
        local_svs.append(dst)

    read_lines = [f"read -formal -sv {p.name}" for p in local_svs] + [f"read -formal -sv {wrapper_path.name}"]
    file_lines = [p.name for p in local_svs] + [wrapper_path.name]
    if engine_override is not None:
        engine = engine_override
    elif mode == "prove":
        engine = "abc pdr"
    elif mode == "bmc" and expect_pass:
        engine = "smtbmc bitwuzla" if shutil.which("bitwuzla") else "abc bmc3"
    else:
        engine = "smtbmc bitwuzla" if shutil.which("bitwuzla") else "smtbmc z3"
    prep_lines = [f"prep -flatten -top {top}"]
    if mode in ("prove", "bmc"):
        prep_lines += ["chformal -cover -remove", "opt -fast", "opt_clean -purge"]
    else:
        prep_lines += ["opt -fast", "opt_clean -purge"]
    if task_name == "vector_irq_prove" and engine == "abc pdr":
        # Lower backend variable selects before AIG export. Keep bits
        # outside the selected range unconstrained.
        prep_lines += ["techmap t:$shiftx", "setundef -anyseq"]
    sby_text = "\n".join([
        "[options]",
        f"mode {mode}",
        f"depth {depth}",
        *([] if (expect_pass and mode != "cover") else ["vcd off"]),
        "",
        "[engines]",
        engine,
        "",
        "[script]",
        *read_lines,
        *prep_lines,
        "",
        "[files]",
        *file_lines,
        "",
    ])
    sby_path = task_dir / f"{task_name}.sby"
    sby_path.write_text(sby_text)

    start = perf_counter()
    key = cache_key(
        "vector-formal",
        task=task_name,
        mode=mode,
        depth=depth,
        top=top,
        expect_pass=expect_pass,
        failed_assertion=failed_assertion,
        engine=engine,
        sby=sby_text,
        files=[[p.name, file_digest(p)] for p in sorted([*local_svs, wrapper_path], key=lambda item: item.name)],
        tools=tool_fingerprints(),
    )
    cached_meta: dict[str, Any] = {}
    out_dir = task_dir / task_name

    def build(payload: Path) -> None:
        run_start = perf_counter()
        res = subprocess.run(
            ["sby", "-f", "--link", sby_path.name],
            cwd=task_dir,
            env=dict(os.environ, COLUMNS=str(len(os.environ.get("TMPDIR", "")) + 256)),
            capture_output=True,
            text=True,
            timeout=timeout,
        )
        uncached_seconds = perf_counter() - run_start
        combined = res.stdout + ("\n" + res.stderr if res.stderr else "")
        passed = res.returncode == 0
        status_path = out_dir / "status"
        solver_status = status_path.read_text().split()[0] if status_path.is_file() else "ERROR"
        if solver_status != ("PASS" if expect_pass else "FAIL") or passed != expect_pass:
            tail = "\n".join(combined.splitlines()[-40:])
            raise AssertionError(f"Formal task {task_name} ({mode}) returned {solver_status} unexpectedly:\n{tail}")
        if failed_assertion is not None:
            assert f"failed assertion {failed_assertion} " in combined, (
                f"{task_name} did not produce a counterexample for {failed_assertion}"
            )
        traces = (
            sorted((out_dir / "engine_0").glob("trace*.yw"))
            or sorted((out_dir / "engine_0").glob("trace*.vcd"))
            if not expect_pass
            else []
        )
        if not expect_pass:
            assert traces, f"{task_name} did not produce a counterexample trace"
        phases = sby_phase_timing(combined)
        (payload / "logfile.txt").write_text(combined if combined.strip() else f"{solver_status}\n")
        shutil.copy2(status_path, payload / "status")
        if traces:
            shutil.copy2(traces[0], payload / "trace.yw")
        (payload / "report.json").write_text(
            json.dumps(
                {
                    "solver_status": solver_status,
                    "phases": phases,
                    "uncachedSeconds": uncached_seconds,
                }
            )
            + "\n"
        )

    def names(payload: Path) -> list[str]:
        expected = ["logfile.txt", "report.json", "status"]
        if not expect_pass:
            expected.append("trace.yw")
        return expected

    def install(payload: Path, receipt: dict[str, Any]) -> None:
        out_dir.mkdir(parents=True, exist_ok=True)
        shutil.copy2(payload / "logfile.txt", out_dir / "logfile.txt")
        shutil.copy2(payload / "status", out_dir / "status")
        if not expect_pass:
            (out_dir / "engine_0").mkdir(parents=True, exist_ok=True)
            shutil.copy2(payload / "trace.yw", out_dir / "engine_0" / "trace.yw")
        cached_meta.update(json.loads((payload / "report.json").read_text()))

    state = artifact("vector-formal", key, build, names, install)
    seconds = perf_counter() - start
    solver_status = (out_dir / "status").read_text().split()[0]
    passed = solver_status == "PASS"
    if solver_status != ("PASS" if expect_pass else "FAIL"):
        raise AssertionError(f"Formal task {task_name} ({mode}) cached status {solver_status} mismatch")
    if failed_assertion is not None:
        log_text = (out_dir / "logfile.txt").read_text()
        assert f"failed assertion {failed_assertion} " in log_text, (
            f"{task_name} did not produce a counterexample for {failed_assertion}"
        )
    if not expect_pass:
        assert (
            list((out_dir / "engine_0").glob("trace*.yw"))
            or list((out_dir / "engine_0").glob("trace*.vcd"))
        ), f"{task_name} missing counterexample trace"
    status = "PASS" if expect_pass else "REJECTED (NEG PASS)"
    scope = "unbounded" if mode == "prove" else ("cover" if mode == "cover" else f"bounded(depth={depth})")
    cache_tag = ", hit" if state["cache"] == "hit" else ""
    print(f"  [FORMAL {status}] {task_name} (mode={mode}, scope={scope}, {seconds:.3f} s{cache_tag})", flush=True)
    return {
        "task": task_name,
        "mode": mode,
        "depth": depth,
        "scope": scope,
        "engine": engine,
        "solver": engine.split()[-1] if engine.startswith("smtbmc ") else engine,
        "expect_pass": expect_pass,
        "passed": passed,
        "solver_status": solver_status,
        "seconds": seconds,
        "uncachedSeconds": cached_meta["uncachedSeconds"],
        "phases": cached_meta["phases"],
        "cache": state["cache"],
    }


def strip_mem_blackbox_init(src: Path, dst: Path) -> Path:
    dst.write_text(src.read_text())
    return dst


def make_int_zvkt_wrapper() -> str:
    op_cases = " || ".join(f"(req_bits_op == 7'd{op})" for op in INT_DIEL_OP_IDS)
    return f"""// SPDX-FileCopyrightText: 2026 Huang Rui <vowstar@gmail.com>
// SPDX-License-Identifier: MIT
module formal_vector_zvkt_int(
  input clock,
  input reset
);
  (* anyseq *) reg flush;
  (* anyseq *) reg req_valid;
  (* anyseq *) reg [3:0] req_bits_tag;
  (* anyseq *) reg [6:0] req_bits_op;
  (* anyseq *) reg [1:0] req_bits_sew;
  (* anyseq *) reg [1:0] req_bits_vxrm;
  (* anyseq *) reg req_bits_signed;
  (* anyseq *) reg req_bits_widening;
  (* anyseq *) reg req_bits_narrowing;
  (* anyseq *) reg req_bits_masked;
  (* anyseq *) reg req_bits_carryMask;
  (* anyseq *) reg [7:0] req_bits_mask;
  (* anyseq *) reg [7:0] req_bits_activeMask;
  (* anyseq *) reg resp_ready;

  // Arbitrary distinct data operands for dual-run miter (including inactive/masked/tail bits)
  (* anyseq *) reg [63:0] a_vs1, a_vs2, a_vs2Hi, a_vd;
  (* anyseq *) reg [63:0] b_vs1, b_vs2, b_vs2Hi, b_vd;

  wire is_diel_op = {op_cases};

  reg init = 1'b1;
  always @(posedge clock) init <= 1'b0;
  always @* begin
    if (init) assume(reset);
    else assume(!reset);
    if (req_valid) assume(is_diel_op);
  end

  wire a_req_ready, a_resp_valid, a_vxsat;
  wire [3:0] a_tag;
  wire [63:0] a_res, a_resHi;
  wire [7:0] a_mres, a_bm, a_bmHi;

  wire b_req_ready, b_resp_valid, b_vxsat;
  wire [3:0] b_tag;
  wire [63:0] b_res, b_resHi;
  wire [7:0] b_mres, b_bm, b_bmHi;

  DitDahA1VectorInt dut_a(
    .clock(clock), .reset(reset), .flush(flush),
    .req_ready(a_req_ready), .req_valid(req_valid),
    .req_bits_tag(req_bits_tag), .req_bits_op(req_bits_op),
    .req_bits_sew(req_bits_sew), .req_bits_vxrm(req_bits_vxrm),
    .req_bits_signed(req_bits_signed), .req_bits_widening(req_bits_widening),
    .req_bits_narrowing(req_bits_narrowing), .req_bits_masked(req_bits_masked),
    .req_bits_carryMask(req_bits_carryMask),
    .req_bits_vs1(a_vs1), .req_bits_vs2(a_vs2), .req_bits_vs2Hi(a_vs2Hi), .req_bits_vd(a_vd),
    .req_bits_mask(req_bits_mask), .req_bits_activeMask(req_bits_activeMask),
    .resp_ready(resp_ready), .resp_valid(a_resp_valid), .resp_bits_tag(a_tag),
    .resp_bits_result(a_res), .resp_bits_resultHi(a_resHi),
    .resp_bits_maskResult(a_mres), .resp_bits_byteMask(a_bm), .resp_bits_byteMaskHi(a_bmHi),
    .resp_bits_vxsat(a_vxsat)
  );

  DitDahA1VectorInt dut_b(
    .clock(clock), .reset(reset), .flush(flush),
    .req_ready(b_req_ready), .req_valid(req_valid),
    .req_bits_tag(req_bits_tag), .req_bits_op(req_bits_op),
    .req_bits_sew(req_bits_sew), .req_bits_vxrm(req_bits_vxrm),
    .req_bits_signed(req_bits_signed), .req_bits_widening(req_bits_widening),
    .req_bits_narrowing(req_bits_narrowing), .req_bits_masked(req_bits_masked),
    .req_bits_carryMask(req_bits_carryMask),
    .req_bits_vs1(b_vs1), .req_bits_vs2(b_vs2), .req_bits_vs2Hi(b_vs2Hi), .req_bits_vd(b_vd),
    .req_bits_mask(req_bits_mask), .req_bits_activeMask(req_bits_activeMask),
    .resp_ready(resp_ready), .resp_valid(b_resp_valid), .resp_bits_tag(b_tag),
    .resp_bits_result(b_res), .resp_bits_resultHi(b_resHi),
    .resp_bits_maskResult(b_mres), .resp_bits_byteMask(b_bm), .resp_bits_byteMaskHi(b_bmHi),
    .resp_bits_vxsat(b_vxsat)
  );

  reg [6:0] latched_op;
  reg data_differed;
  always @(posedge clock) begin
    if (reset) begin
      latched_op <= 7'd0;
      data_differed <= 1'b0;
    end else begin
      assert(a_req_ready == b_req_ready);
      assert(a_resp_valid == b_resp_valid);
      if (a_resp_valid) assert(a_tag == b_tag);
      if (req_valid && a_req_ready && !flush) begin
        latched_op <= req_bits_op;
        data_differed <= (a_vs1 != b_vs1) || (a_vs2 != b_vs2);
      end
      // Cover witnesses across ALU, Mul/MAC (2-cycle), and Zvbb with distinct operands
      cover(a_resp_valid && (latched_op == 7'd0) && data_differed);
      cover(a_resp_valid && (latched_op == 7'd39) && data_differed);
      cover(a_resp_valid && (latched_op == 7'd57) && data_differed);
    end
  end
endmodule
"""


def make_perm_zvkt_wrapper(op_ids: list[int], max_vl: int | None = None) -> str:
    op_cases = " || ".join(f"(req_bits_op == 6'd{op})" for op in op_ids)
    vl_assume = f"      assume(req_bits_vl <= 8'd{max_vl});\n" if max_vl is not None else ""
    return f"""// SPDX-FileCopyrightText: 2026 Huang Rui <vowstar@gmail.com>
// SPDX-License-Identifier: MIT
module formal_vector_zvkt_perm(
  input clock,
  input reset
);
  (* anyseq *) reg flush;
  (* anyseq *) reg req_valid;
  (* anyseq *) reg [2:0] req_bits_tag;
  (* anyseq *) reg [5:0] req_bits_op;
  (* anyseq *) reg [1:0] req_bits_sew;
  (* anyseq *) reg [2:0] req_bits_lmul;
  (* anyseq *) reg [2:0] req_bits_frm;
  (* anyseq *) reg req_bits_widening, req_bits_ordered, req_bits_masked, req_bits_ta, req_bits_ma;
  (* anyseq *) reg [7:0] req_bits_vl;
  (* anyseq *) reg [6:0] req_bits_vstart;
  (* anyseq *) reg [4:0] req_bits_vs1, req_bits_vs2, req_bits_vd;
  (* anyseq *) reg [127:0] req_bits_v0Mask;
  (* anyseq *) reg resp_ready;
  (* anyseq *) reg vrfRead_req_ready, vrfRead_resp_valid, vrfWrite_req_ready;

  // Arbitrary distinct scalar & VRF data for dual-run miter
  (* anyseq *) reg [63:0] a_scalar, b_scalar;
  (* anyseq *) reg [63:0] a_vrf_rdata, b_vrf_rdata;

  wire is_diel_op = {op_cases};
  // Spec 33.2.15 control-operand exemptions:
  //   - rs1 scalar offset on vslideup.vx(21), vslidedown.vx(23), vrgather.vx(28)
  //   - vs1 index elements on vrgather.vv(27), vrgatherei16.vv(30)
  wire scalar_is_ctrl = (req_bits_op == 6'd21) || (req_bits_op == 6'd23) || (req_bits_op == 6'd28);

  reg init = 1'b1;
  always @(posedge clock) init <= 1'b0;
  always @* begin
    if (init) assume(reset);
    else assume(!reset);
    if (req_valid) begin
      assume(is_diel_op);
      assume(req_bits_vstart == 7'd0);
{vl_assume}      if (scalar_is_ctrl) assume(a_scalar == b_scalar);
    end
  end

  wire a_req_ready, a_resp_valid, a_hasScalar, a_setVsDirty, a_fault;
  wire [2:0] a_tag;
  wire [63:0] a_scalarRes, a_cause, a_tval;
  wire [4:0] a_fflags;
  wire a_rd_req_valid, a_rd_resp_ready, a_wr_req_valid;
  wire [5:0] a_rd_addr, a_wr_addr;
  wire [63:0] a_wr_data;
  wire [7:0] a_wr_bm;

  wire b_req_ready, b_resp_valid, b_hasScalar, b_setVsDirty, b_fault;
  wire [2:0] b_tag;
  wire [63:0] b_scalarRes, b_cause, b_tval;
  wire [4:0] b_fflags;
  wire b_rd_req_valid, b_rd_resp_ready, b_wr_req_valid;
  wire [5:0] b_rd_addr, b_wr_addr;
  wire [63:0] b_wr_data;
  wire [7:0] b_wr_bm;

  // Pure module-boundary tracker for VRF read channel & gather vs1 index reads (Spec 33.2.15)
  reg [5:0] latched_op;
  reg [4:0] latched_vs1;
  reg [2:0] latched_lmul;
  reg [5:0] last_rd_addr;
  reg rd_pending;
  always @(posedge clock) begin
    if (reset) begin
      latched_op <= 6'd0;
      latched_vs1 <= 5'd0;
      latched_lmul <= 3'd0;
      last_rd_addr <= 6'd0;
      rd_pending <= 1'b0;
    end else begin
      if (req_valid && a_req_ready && !flush) begin
        latched_op <= req_bits_op;
        latched_vs1 <= req_bits_vs1;
        latched_lmul <= req_bits_lmul;
      end
      if (flush) begin
        rd_pending <= 1'b0;
      end else if (a_rd_req_valid && vrfRead_req_ready) begin
        rd_pending <= 1'b1;
        last_rd_addr <= a_rd_addr;
      end else if (vrfRead_resp_valid && a_rd_resp_ready) begin
        rd_pending <= 1'b0;
      end
    end
  end
  always @* begin
    if (!reset) begin
      // Standard 1-cycle+ VRF response protocol: resp_valid only after an accepted read req
      assume(!vrfRead_resp_valid || rd_pending);
      // Legal non-wrapping vs1 alignment for gather ops (enforced by VectorTop decoder)
      if (req_valid && ((req_bits_op == 6'd27) || (req_bits_op == 6'd30))) begin
        assume(req_bits_lmul <= 3'd3 || req_bits_lmul >= 3'd5);
        if (req_bits_lmul == 3'd1) assume(req_bits_vs1[0] == 1'b0);
        if (req_bits_lmul == 3'd2) assume(req_bits_vs1[1:0] == 2'b0);
        if (req_bits_lmul == 3'd3) assume(req_bits_vs1[2:0] == 3'b0);
        if (req_bits_op == 6'd30) assume(req_bits_vs1 <= 5'd24);
      end
    end
  end
  wire [6:0] vs1_base_addr = {{1'b0, latched_vs1, 1'b0}};
  wire [6:0] lmul_words = (latched_lmul == 3'd1) ? 7'd4 :
                          (latched_lmul == 3'd2) ? 7'd8 :
                          (latched_lmul == 3'd3) ? 7'd16 : 7'd2;
  wire is_gather_vv = (latched_op == 6'd27) || (latched_op == 6'd30);
  // For vrgatherei16, index EMUL can be up to 2*LMUL (cap conservatively at 16 words)
  wire [6:0] idx_words = (latched_op == 6'd30) ? ((lmul_words < 7'd8) ? (lmul_words << 1) : 7'd16) : lmul_words;
  wire gather_idx_read = is_gather_vv && ({{1'b0, last_rd_addr}} >= vs1_base_addr) && ({{1'b0, last_rd_addr}} < (vs1_base_addr + idx_words));
  wire [63:0] b_vrf_rdata_eff = gather_idx_read ? a_vrf_rdata : b_vrf_rdata;

  DitDahA1VectorPerm dut_a(
    .clock(clock), .reset(reset), .flush(flush),
    .req_ready(a_req_ready), .req_valid(req_valid),
    .req_bits_tag(req_bits_tag), .req_bits_op(req_bits_op),
    .req_bits_sew(req_bits_sew), .req_bits_lmul(req_bits_lmul), .req_bits_frm(req_bits_frm),
    .req_bits_widening(req_bits_widening), .req_bits_ordered(req_bits_ordered),
    .req_bits_masked(req_bits_masked), .req_bits_ta(req_bits_ta), .req_bits_ma(req_bits_ma),
    .req_bits_vl(req_bits_vl), .req_bits_vstart(req_bits_vstart),
    .req_bits_vs1(req_bits_vs1), .req_bits_vs2(req_bits_vs2), .req_bits_vd(req_bits_vd),
    .req_bits_scalar(a_scalar), .req_bits_v0Mask(req_bits_v0Mask),
    .resp_ready(resp_ready), .resp_valid(a_resp_valid), .resp_bits_tag(a_tag),
    .resp_bits_hasScalar(a_hasScalar), .resp_bits_scalarResult(a_scalarRes),
    .resp_bits_fflags(a_fflags), .resp_bits_setVsDirty(a_setVsDirty),
    .resp_bits_fault(a_fault), .resp_bits_cause(a_cause), .resp_bits_tval(a_tval),
    .vrfRead_0_req_ready(vrfRead_req_ready), .vrfRead_0_req_valid(a_rd_req_valid),
    .vrfRead_0_req_bits_addr(a_rd_addr), .vrfRead_0_resp_ready(a_rd_resp_ready),
    .vrfRead_0_resp_valid(vrfRead_resp_valid), .vrfRead_0_resp_bits_data(a_vrf_rdata),
    .vrfWrite_0_req_ready(vrfWrite_req_ready), .vrfWrite_0_req_valid(a_wr_req_valid),
    .vrfWrite_0_req_bits_addr(a_wr_addr), .vrfWrite_0_req_bits_data(a_wr_data),
    .vrfWrite_0_req_bits_byteMask(a_wr_bm),
    .fpRedReq_ready(1'b0), .fpRedResp_valid(1'b0),
    .fpRedResp_bits_tag(4'd0), .fpRedResp_bits_result(64'd0), .fpRedResp_bits_resultHi(64'd0),
    .fpRedResp_bits_maskResult(4'd0), .fpRedResp_bits_byteMask(8'd0),
    .fpRedResp_bits_byteMaskHi(8'd0), .fpRedResp_bits_fflags(5'd0)
  );

  DitDahA1VectorPerm dut_b(
    .clock(clock), .reset(reset), .flush(flush),
    .req_ready(b_req_ready), .req_valid(req_valid),
    .req_bits_tag(req_bits_tag), .req_bits_op(req_bits_op),
    .req_bits_sew(req_bits_sew), .req_bits_lmul(req_bits_lmul), .req_bits_frm(req_bits_frm),
    .req_bits_widening(req_bits_widening), .req_bits_ordered(req_bits_ordered),
    .req_bits_masked(req_bits_masked), .req_bits_ta(req_bits_ta), .req_bits_ma(req_bits_ma),
    .req_bits_vl(req_bits_vl), .req_bits_vstart(req_bits_vstart),
    .req_bits_vs1(req_bits_vs1), .req_bits_vs2(req_bits_vs2), .req_bits_vd(req_bits_vd),
    .req_bits_scalar(b_scalar), .req_bits_v0Mask(req_bits_v0Mask),
    .resp_ready(resp_ready), .resp_valid(b_resp_valid), .resp_bits_tag(b_tag),
    .resp_bits_hasScalar(b_hasScalar), .resp_bits_scalarResult(b_scalarRes),
    .resp_bits_fflags(b_fflags), .resp_bits_setVsDirty(b_setVsDirty),
    .resp_bits_fault(b_fault), .resp_bits_cause(b_cause), .resp_bits_tval(b_tval),
    .vrfRead_0_req_ready(vrfRead_req_ready), .vrfRead_0_req_valid(b_rd_req_valid),
    .vrfRead_0_req_bits_addr(b_rd_addr), .vrfRead_0_resp_ready(b_rd_resp_ready),
    .vrfRead_0_resp_valid(vrfRead_resp_valid), .vrfRead_0_resp_bits_data(b_vrf_rdata_eff),
    .vrfWrite_0_req_ready(vrfWrite_req_ready), .vrfWrite_0_req_valid(b_wr_req_valid),
    .vrfWrite_0_req_bits_addr(b_wr_addr), .vrfWrite_0_req_bits_data(b_wr_data),
    .vrfWrite_0_req_bits_byteMask(b_wr_bm),
    .fpRedReq_ready(1'b0), .fpRedResp_valid(1'b0),
    .fpRedResp_bits_tag(4'd0), .fpRedResp_bits_result(64'd0), .fpRedResp_bits_resultHi(64'd0),
    .fpRedResp_bits_maskResult(4'd0), .fpRedResp_bits_byteMask(8'd0),
    .fpRedResp_bits_byteMaskHi(8'd0), .fpRedResp_bits_fflags(5'd0)
  );

  always @(posedge clock) begin
    if (!reset) begin
      assert(a_req_ready == b_req_ready);
      assert(a_resp_valid == b_resp_valid);
      assert(a_rd_req_valid == b_rd_req_valid);
      assert(a_rd_resp_ready == b_rd_resp_ready);
      assert(a_wr_req_valid == b_wr_req_valid);
      if (a_rd_req_valid) assert(a_rd_addr == b_rd_addr);
      if (a_wr_req_valid) begin
        assert(a_wr_addr == b_wr_addr);
        assert(a_wr_bm == b_wr_bm);
      end
      // Cover distinct-data witnesses for mask-logical, vmv.x.s, vmv1r, vslide1up, and vrgather.vv
      cover(a_wr_req_valid && (latched_op == 6'd0));
      cover(a_resp_valid && (latched_op == 6'd15));
      cover(a_resp_valid && (latched_op == 6'd17));
      cover(a_resp_valid && (latched_op == 6'd25) && (a_scalar != b_scalar));
      cover(a_resp_valid && (latched_op == 6'd27));
    end
  end
endmodule
"""


def make_fp_slide1_zvkt_wrapper(inductive_width: int | None = None) -> str:
    ind_decls = (
        f"  wire [{inductive_width - 1}:0] a_ctrl, b_ctrl;\n  wire a_dom_ok, b_dom_ok;\n"
        if inductive_width is not None
        else ""
    )
    ind_a = ".formal_ctrl(a_ctrl), .formal_dom_ok(a_dom_ok), " if inductive_width is not None else ""
    ind_b = ".formal_ctrl(b_ctrl), .formal_dom_ok(b_dom_ok), " if inductive_width is not None else ""
    ind_asserts = (
        "      assert(a_ctrl == b_ctrl);\n      assert(a_dom_ok && b_dom_ok);\n"
        if inductive_width is not None
        else ""
    )
    return f"""// SPDX-FileCopyrightText: 2026 Huang Rui <vowstar@gmail.com>
// SPDX-License-Identifier: MIT
module formal_vector_zvkt_fpslide(
  input clock,
  input reset
);
  (* anyseq *) reg flush;
  (* anyseq *) reg dispatch_valid;
  (* anyseq *) reg [2:0] tag;
  (* anyseq *) reg is_down;
  (* anyseq *) reg [4:0] vd, vs2, rs1;
  (* anyseq *) reg vm;
  (* anyseq *) reg [7:0] vl;
  (* anyseq *) reg [2:0] sew;
  (* anyseq *) reg [2:0] lmul;
  (* anyseq *) reg ta, ma;
  (* anyseq *) reg [2:0] frm;
  (* anyseq *) reg commit_ready;

  // Arbitrary distinct FP scalar bit patterns (NaN / subnormal / +-0 / Inf / normal)
  (* anyseq *) reg [63:0] a_fpScalar, b_fpScalar;
  (* anyseq *) reg [63:0] a_s1, b_s1, a_s2, b_s2;

  // Encoding for vfslide1up.vf (f6=0x0e, f3=5) and vfslide1down.vf (f6=0x0f, f3=5)
  wire [5:0] f6 = is_down ? 6'h0f : 6'h0e;
  wire [31:0] insn = {{f6, vm, vs2, rs1, 3'd5, vd, 7'h57}};
  wire [63:0] vtype = {{56'd0, ma, ta, sew, lmul}};

  reg init = 1'b1;
  always @(posedge clock) init <= 1'b0;
  always @* begin
    if (init) assume(reset);
    else assume(!reset);
    assume(sew == 3'd2 || sew == 3'd3); // FP32 or FP64
    assume(lmul == 3'd0);               // m1 for fast unbounded induction
    assume(frm <= 3'd4);
    assume(vl <= 8'd4);
  end

  wire a_idle, a_disp_ready, a_comm_valid, a_fault;
  wire b_idle, b_disp_ready, b_comm_valid, b_fault;
{ind_decls}
  DitDahA1VectorTop dut_a(
    .clock(clock), .reset(reset), .flush(flush), .storeAllowed(1'b1),
    .idle(a_idle), {ind_a}.dispatch_ready(a_disp_ready), .dispatch_valid(dispatch_valid),
    .dispatch_bits_tag(tag), .dispatch_bits_instruction(insn), .dispatch_bits_pc(64'h80000000),
    .dispatch_bits_scalar1(a_s1), .dispatch_bits_scalar2(a_s2), .dispatch_bits_fpScalar(a_fpScalar),
    .dispatch_bits_csr_vstart(7'd0), .dispatch_bits_csr_vxsat(1'b0), .dispatch_bits_csr_vxrm(2'd0),
    .dispatch_bits_csr_vl(vl), .dispatch_bits_csr_vtype(vtype), .dispatch_bits_csr_vlenb(16'd16),
    .dispatch_bits_csr_vsState(2'd3), .dispatch_bits_csr_fsState(2'd3), .dispatch_bits_csr_fflags(5'd0),
    .dispatch_bits_csr_vectorEnabled(1'b1), .dispatch_bits_csr_fpEnabled(1'b1), .dispatch_bits_csr_frm(frm),
    .dispatch_bits_privilege(2'd3),
    .commit_ready(commit_ready), .commit_valid(a_comm_valid), .commit_bits_fault(a_fault),
    .pmp_config(128'd0), .pmp_address(480'd0),
    .translation_request_ready(1'b0), .translation_response_valid(1'b0),
    .translation_response_bits_address(64'd0), .translation_response_bits_fault(1'b0),
    .translation_response_bits_cause(64'd0), .tlbInvalidate(1'b0),
    .wideMem_request_ready(1'b0), .wideMem_response_valid(1'b0),
    .wideMem_response_bits_data(64'd0), .wideMem_response_bits_fault(1'b0), .wideMem_response_bits_tag(8'd0),
    .slowMem_request_ready(1'b0), .slowMem_response_valid(1'b0),
    .slowMem_response_bits_data(64'd0), .slowMem_response_bits_fault(1'b0)
  );

  DitDahA1VectorTop dut_b(
    .clock(clock), .reset(reset), .flush(flush), .storeAllowed(1'b1),
    .idle(b_idle), {ind_b}.dispatch_ready(b_disp_ready), .dispatch_valid(dispatch_valid),
    .dispatch_bits_tag(tag), .dispatch_bits_instruction(insn), .dispatch_bits_pc(64'h80000000),
    .dispatch_bits_scalar1(b_s1), .dispatch_bits_scalar2(b_s2), .dispatch_bits_fpScalar(b_fpScalar),
    .dispatch_bits_csr_vstart(7'd0), .dispatch_bits_csr_vxsat(1'b0), .dispatch_bits_csr_vxrm(2'd0),
    .dispatch_bits_csr_vl(vl), .dispatch_bits_csr_vtype(vtype), .dispatch_bits_csr_vlenb(16'd16),
    .dispatch_bits_csr_vsState(2'd3), .dispatch_bits_csr_fsState(2'd3), .dispatch_bits_csr_fflags(5'd0),
    .dispatch_bits_csr_vectorEnabled(1'b1), .dispatch_bits_csr_fpEnabled(1'b1), .dispatch_bits_csr_frm(frm),
    .dispatch_bits_privilege(2'd3),
    .commit_ready(commit_ready), .commit_valid(b_comm_valid), .commit_bits_fault(b_fault),
    .pmp_config(128'd0), .pmp_address(480'd0),
    .translation_request_ready(1'b0), .translation_response_valid(1'b0),
    .translation_response_bits_address(64'd0), .translation_response_bits_fault(1'b0),
    .translation_response_bits_cause(64'd0), .tlbInvalidate(1'b0),
    .wideMem_request_ready(1'b0), .wideMem_response_valid(1'b0),
    .wideMem_response_bits_data(64'd0), .wideMem_response_bits_fault(1'b0), .wideMem_response_bits_tag(8'd0),
    .slowMem_request_ready(1'b0), .slowMem_response_valid(1'b0),
    .slowMem_response_bits_data(64'd0), .slowMem_response_bits_fault(1'b0)
  );

  always @(posedge clock) begin
    if (!reset) begin
      assert(a_idle == b_idle);
      assert(a_disp_ready == b_disp_ready);
      assert(a_comm_valid == b_comm_valid);
      if (a_comm_valid) assert(a_fault == b_fault);
{ind_asserts}      // Cover both vfslide1up.vf and vfslide1down.vf completing with distinct FP scalars
      cover(a_comm_valid && !a_fault && !is_down && (a_fpScalar != b_fpScalar));
      cover(a_comm_valid && !a_fault && is_down && (a_fpScalar != b_fpScalar));
    end
  end
endmodule
"""


def instrument_fpslide_inductive(rtl_dir: Path, out_dir: Path) -> tuple[Path, Path, Path, int]:
    """Attach read-only control-equality and domain probes for k-induction."""
    vrf_txt = (rtl_dir / "DitDahA1VectorVrf.sv").read_text()
    vrf_out = out_dir / "formal_DitDahA1VectorVrf.sv"
    vrf_port = "  output [127:0] v0Full\n);"
    assert vrf_port in vrf_txt, "Could not locate v0Full port in DitDahA1VectorVrf.sv"
    vrf_txt = vrf_txt.replace(
        vrf_port,
        "  output [127:0] v0Full,\n  output [7:0]   formal_vrf_ctrl\n);",
        1,
    )
    vrf_txt = vrf_txt.replace(
        "endmodule",
        "  assign formal_vrf_ctrl = {fresh, fresh_0, fresh_1, fresh_2, held, held_0, held_1, held_2};\nendmodule",
        1,
    )
    vrf_out.write_text(vrf_txt)

    sram_out = out_dir / "vrf_l0_bank_16x8.sv"
    sram_out.write_text("""module vrf_l0_bank_16x8(
  input  [3:0] R0_addr,
  input        R0_en,
               R0_clk,
  output [7:0] R0_data,
  input  [3:0] W0_addr,
  input        W0_en,
               W0_clk,
  input  [7:0] W0_data
);
  (* anyseq *) reg [7:0] any_rdata;
  assign R0_data = any_rdata;
endmodule
""")

    top_txt = (rtl_dir / "DitDahA1VectorTop.sv").read_text()
    widths: dict[str, int] = {}
    for m in re.finditer(r"^\s*reg\s+(?:\[(\d+):0\]\s+)?(\w+);", top_txt, re.M):
        widths[m.group(2)] = int(m.group(1)) + 1 if m.group(1) else 1

    def sum_w(names: list[str]) -> int:
        return sum(widths[n] for n in names)

    q_fields = [
        "disp_tag", "disp_instruction", "disp_vl", "disp_vtypeLo", "disp_vill",
        "disp_vstart", "disp_frm", "engine", "isVset", "noBody",
        "vstartNonZero", "lastBeat", "vlMinus1", "fpOp", "fpKind", "fpScalarVf",
        "fpWid", "fpNar", "fpWideVs2", "fpRdVs1", "fpRdVs2", "fpRdVd",
        "fpWrMask", "fpWidenRed", "fpIsMerge", "canStream", "streamClass",
        "isStreamVid",
    ]
    q_w = sum_w([f"decQ_0_{f}" for f in q_fields])

    d1_fields = [
        "d1Disp_tag", "d1Disp_csr_vl", "d1Disp_csr_vtype", "d1Disp_csr_vstart",
        "d1Disp_csr_frm", "d1Disp_instruction", "d1Disp_csr_vectorEnabled",
        "d1Disp_csr_fpEnabled", "d1LastBeat", "d1VlMinus1", "d1FpOp",
        "d1FpScalarVf", "d1FpIsMerge", "d1NarrowRegs", "d1WideEmul",
        "d1WideEmulOk", "d1WideLmulFp", "d1Emul16Ok", "d1Emul16U3",
        "d1Emul16Regs", "d1ExtOk0", "d1ExtOk1", "d1ExtOk2", "d1IntOp",
        "d1IntSigned", "d1IntWid", "d1IntNar", "d1IntWideVs2", "d1IntWideVd",
        "d1IntMaskDest", "d1IntCarryMask", "d1IntNeedsVs1", "d1IntNeedsVs2",
        "d1IntNeedsVd", "d1IntExtShift",
    ]
    d1_w = sum_w(d1_fields)

    disp_fields = [
        "disp_tag", "disp_vl", "disp_vtypeLo", "disp_vstart",
        "disp_frm", "disp_instruction",
    ]
    disp_w = sum_w(disp_fields)
    cb_w = widths["commitBuf_tag"]
    # A slot always receives its own index as tag. Elaboration can
    # constant-fold the tag while retaining the per-slot fault register.
    tag_w = widths["commitHeadTag"]
    cs_w = tag_w + widths["commitSlots_0_fault"]

    direct_ctrl = [
        "state", "isBeatStreamReg", "activeLoaded", "faulted", "curStreamClass",
        "vlMinus1Reg", "decEngine", "decNoBody", "decVstartNonZero",
        "decLastBeat", "isStreamMaskCmpReg", "isStreamVidReg", "beatIdx",
        "lastBeatReg", "maskBeatIdx", "rdSent", "rdSent_0", "rdSent_1",
        "rdSent_2", "rdGot", "rdGot_0", "rdGot_1", "rdGot_2", "execSent",
        "execGot", "wrSent", "fpAuxRdEn", "fpAuxWrEn", "fpAuxAddr", "fpOpReg",
        "fpKindReg", "fpWidReg", "fpNarReg", "fpWideVs2Reg", "fpRdVs1Reg",
        "fpRdVs2Reg", "fpRdVdReg", "fpWrMaskReg", "fpWidenRedReg",
        "fpIsMergeReg", "fpRedPhase", "fpSlidePhase", "fpSlideEdgeReg",
        "fpSlideSrcIdx", "fpUnitIdleReg", "commitSlotValid", "commitSlotValid_0",
        "commitSlotValid_1", "commitSlotValid_2", "commitSlotValid_3",
        "commitSlotValid_4", "commitSlotValid_5", "commitSlotValid_6",
        "commitHeadTag", "lsuActive", "permActive", "d1Valid", "d1IsVset",
        "d1VstartZero", "d1FpIsOpcode", "d1FpHitSew", "d1FpKind", "d1FpWid",
        "d1FpNar", "d1FpWideVs2", "d1FpRdVs1", "d1FpRdVs2", "d1FpWrMask",
        "d1IntValid", "d1PermMatched", "d1LsuIsOp", "decQHead", "decQTail",
        "decQCount",
    ]
    fp_elem_w = widths["fpElem"]
    ctrl_w = (
        sum_w(direct_ctrl) + fp_elem_w + 8
        + 10 * q_w + d1_w + disp_w + cb_w + 8 * cs_w
    )

    extra_lines: list[str] = []
    for i in range(8):
        extra_lines.append(f"  wire _f_occ_{i} = ((({i} - decQHead) & 3'd7) < decQCount);")
        q_concat = ", ".join(f"decQ_{i}_{f}" for f in q_fields)
        extra_lines.append(f"  wire [{q_w - 1}:0] _f_q_{i} = _f_occ_{i} ? {{{q_concat}}} : {q_w}'d0;")
    q0_concat = ", ".join(f"decQ0Reg_{f}" for f in q_fields)
    q1_concat = ", ".join(f"decQ1Reg_{f}" for f in q_fields)
    extra_lines.append(f"  wire [{q_w - 1}:0] _f_q0 = (decQCount != 4'd0) ? {{{q0_concat}}} : {q_w}'d0;")
    extra_lines.append(f"  wire [{q_w - 1}:0] _f_q1 = (decQCount > 4'd1) ? {{{q1_concat}}} : {q_w}'d0;")
    extra_lines.append(f"  wire [{d1_w - 1}:0] _f_d1 = d1Valid ? {{{', '.join(d1_fields)}}} : {d1_w}'d0;")
    extra_lines.append(
        f"  wire [{disp_w - 1}:0] _f_disp = (state != 6'd0 || activeLoaded) ? {{{', '.join(disp_fields)}}} : {disp_w}'d0;"
    )
    extra_lines.append(f"  wire [{cb_w - 1}:0] _f_cb = (state == 6'd16) ? {{commitBuf_tag}} : {cb_w}'d0;")
    cs_valids = ["commitSlotValid"] + [f"commitSlotValid_{i}" for i in range(7)]
    for i, cv in enumerate(cs_valids):
        tag = f"commitSlots_{i}_tag"
        if tag not in widths:
            tag = f"{tag_w}'d{i}"
        extra_lines.append(
            f"  wire [{cs_w - 1}:0] _f_cs_{i} = {cv} ? {{{tag}, commitSlots_{i}_fault}} : {cs_w}'d0;"
        )

    ctrl_terms = (
        direct_ctrl + ["_f_fpElem", "_vrf_formal_ctrl"]
        + [f"_f_q_{i}" for i in range(8)]
        + ["_f_q0", "_f_q1", "_f_d1", "_f_disp", "_f_cb"]
        + [f"_f_cs_{i}" for i in range(8)]
    )
    extra_lines.append(f"  assign formal_ctrl = {{{', '.join(ctrl_terms)}}};")

    def q_ok(prefix: str) -> str:
        return (
            f"(({prefix}engine == 3'd0 || {prefix}engine == 3'd3) && !{prefix}isVset"
            f" && !{prefix}canStream && ({prefix}fpKind == 3'd4 || {prefix}fpKind == 3'd5)"
            f" && !{prefix}vstartNonZero)"
        )

    q0_match = " && ".join(
        f"(!((decQCount != 4'd0) && (decQHead == 3'd{i})) || (_f_q0 == _f_q_{i}))" for i in range(8)
    )
    q1_match = " && ".join(
        f"(!((decQCount > 4'd1) && (((decQHead + 3'd1) & 3'd7) == 3'd{i})) || (_f_q1 == _f_q_{i}))"
        for i in range(8)
    )
    dom_terms = [
        # A slide-only stream cannot own a fault-only-first dispatch hold.
        "!fofPending",
        "!permAuxPending",
        "!lsuActive",
        "!permActive",
        "!isBeatStreamReg",
        "(state == 6'd0 || state == 6'd16 || state == 6'd23 || state == 6'd24)",
        "((state == 6'd0 && !activeLoaded) || ((decEngine == 3'd0 || decEngine == 3'd3) && (fpKindReg == 3'd4 || fpKindReg == 3'd5)))",
        "(decQCount <= 4'd8)",
        "(decQTail == ((decQHead + decQCount[2:0]) & 3'd7))",
        "(!d1Valid || (!d1IsVset && d1FpIsOpcode && d1FpHitSew && (d1FpKind == 3'd4 || d1FpKind == 3'd5)"
        " && !d1IntValid && !d1PermMatched && !d1LsuIsOp && d1VstartZero && !d1FpWid && !d1FpNar && !d1FpWrMask)"
        " && (d1Disp_csr_vtype[63:8] == 56'd0) && (d1Disp_csr_vtype[5:3] == 3'd2 || d1Disp_csr_vtype[5:3] == 3'd3)"
        " && (d1Disp_csr_vtype[2:0] == 3'd0) && (d1Disp_csr_vl <= 8'd4) && (d1Disp_csr_vstart == 7'd0)"
        " && (d1Disp_csr_frm <= 3'd4) && (d1Disp_csr_vectorEnabled == 1'b1) && (d1Disp_csr_fpEnabled == 1'b1))",
        f"((decQCount == 4'd0) || {q_ok('decQ0Reg_')})",
        f"((decQCount <= 4'd1) || {q_ok('decQ1Reg_')})",
        *[f"(!_f_occ_{i} || {q_ok(f'decQ_{i}_')})" for i in range(8)],
        f"({q0_match})",
        f"({q1_match})",
    ]
    extra_lines.append("  assign formal_dom_ok = " + " &&\n    ".join(dom_terms) + ";")

    top_txt = top_txt.replace(
        "  output         idle,\n",
        f"  output         idle,\n  output [{ctrl_w - 1}:0] formal_ctrl,\n  output         formal_dom_ok,\n  output         ",
        1,
    )
    top_txt = top_txt.replace(
        "  wire [127:0]     _vrf_v0Full;\n",
        f"  wire [127:0]     _vrf_v0Full;\n  wire [7:0]       _vrf_formal_ctrl;\n  wire [{fp_elem_w - 1}:0]       _f_fpElem = (state == 6'd23 || state == 6'd24) ? fpElem : {fp_elem_w}'d0;\n",
        1,
    )
    top_txt = top_txt.replace(
        "    .v0Full                         (_vrf_v0Full)\n",
        "    .v0Full                         (_vrf_v0Full),\n    .formal_vrf_ctrl                (_vrf_formal_ctrl)\n",
        1,
    )
    top_txt = top_txt.replace(
        "endmodule",
        "\n".join(extra_lines) + "\nendmodule",
        1,
    )
    top_out = out_dir / "formal_DitDahA1VectorTop.sv"
    top_out.write_text(top_txt)
    return top_out, vrf_out, sram_out, ctrl_w


def make_vrf_wrapper() -> str:
    return """// SPDX-FileCopyrightText: 2026 Huang Rui <vowstar@gmail.com>
// SPDX-License-Identifier: MIT
module formal_vector_vrf(
  input clock,
  input reset
);
  (* anyseq *) reg r0_valid, r1_valid, r2_valid, ar_valid;
  (* anyseq *) reg [5:0] r0_addr, r1_addr, r2_addr, ar_addr;
  (* anyseq *) reg r0_rdy, r1_rdy, r2_rdy, ar_rdy;
  (* anyseq *) reg w_valid, aw_valid;
  (* anyseq *) reg [5:0] w_addr, aw_addr;
  (* anyseq *) reg [63:0] w_data, aw_data;
  (* anyseq *) reg [7:0] w_bm, aw_bm;

  reg init = 1'b1;
  always @(posedge clock) init <= 1'b0;
  always @* begin
    if (init) assume(reset);
    else assume(!reset);
  end

  wire r0_req_rdy, r1_req_rdy, r2_req_rdy, ar_req_rdy;
  wire r0_resp_v, r1_resp_v, r2_resp_v, ar_resp_v;
  wire [63:0] r0_data, r1_data, r2_data, ar_data;
  wire w_req_rdy, aw_req_rdy;
  wire [7:0] v0_mask;
  wire [127:0] v0_full;

  DitDahA1VectorVrf dut(
    .clock(clock), .reset(reset),
    .lanes_0_read_0_req_ready(r0_req_rdy), .lanes_0_read_0_req_valid(r0_valid),
    .lanes_0_read_0_req_bits_addr(r0_addr), .lanes_0_read_0_resp_ready(r0_rdy),
    .lanes_0_read_0_resp_valid(r0_resp_v), .lanes_0_read_0_resp_bits_data(r0_data),
    .lanes_0_read_1_req_ready(r1_req_rdy), .lanes_0_read_1_req_valid(r1_valid),
    .lanes_0_read_1_req_bits_addr(r1_addr), .lanes_0_read_1_resp_ready(r1_rdy),
    .lanes_0_read_1_resp_valid(r1_resp_v), .lanes_0_read_1_resp_bits_data(r1_data),
    .lanes_0_read_2_req_ready(r2_req_rdy), .lanes_0_read_2_req_valid(r2_valid),
    .lanes_0_read_2_req_bits_addr(r2_addr), .lanes_0_read_2_resp_ready(r2_rdy),
    .lanes_0_read_2_resp_valid(r2_resp_v), .lanes_0_read_2_resp_bits_data(r2_data),
    .lanes_0_auxRead_req_ready(ar_req_rdy), .lanes_0_auxRead_req_valid(ar_valid),
    .lanes_0_auxRead_req_bits_addr(ar_addr), .lanes_0_auxRead_resp_ready(ar_rdy),
    .lanes_0_auxRead_resp_valid(ar_resp_v), .lanes_0_auxRead_resp_bits_data(ar_data),
    .lanes_0_write_req_ready(w_req_rdy), .lanes_0_write_req_valid(w_valid),
    .lanes_0_write_req_bits_addr(w_addr), .lanes_0_write_req_bits_data(w_data),
    .lanes_0_write_req_bits_byteMask(w_bm),
    .lanes_0_auxWrite_req_ready(aw_req_rdy), .lanes_0_auxWrite_req_valid(aw_valid),
    .lanes_0_auxWrite_req_bits_addr(aw_addr), .lanes_0_auxWrite_req_bits_data(aw_data),
    .lanes_0_auxWrite_req_bits_byteMask(aw_bm),
    .lanes_0_v0Mask(v0_mask), .v0Full(v0_full)
  );

  wire w_fire = w_valid && w_req_rdy;
  wire aw_fire = aw_valid && aw_req_rdy;
  wire [3:0] fire = {ar_valid && ar_req_rdy, r2_valid && r2_req_rdy,
                     r1_valid && r1_req_rdy, r0_valid && r0_req_rdy};
  wire [3:0] valid = {ar_resp_v, r2_resp_v, r1_resp_v, r0_resp_v};
  wire [3:0] ready = {ar_rdy, r2_rdy, r1_rdy, r0_rdy};
  wire [5:0] addr [0:3];
  assign {addr[3], addr[2], addr[1], addr[0]} = {ar_addr, r2_addr, r1_addr, r0_addr};
  wire [63:0] data [0:3];
  assign {data[3], data[2], data[1], data[0]} = {ar_data, r2_data, r1_data, r0_data};

  function [1:0] bank(input [5:0] a);
    bank = a[1:0] + a[3:2] + {1'b0, a[4]};
  endfunction

  reg [127:0] ref_v0;
  always @(posedge clock) begin
    if (reset) ref_v0 <= 0;
    else begin
      assert(v0_full == ref_v0);
      assert(w_req_rdy);
      assert(aw_req_rdy == (!w_valid || bank(w_addr) != bank(aw_addr)));
      for (integer b = 0; b < 8; b = b + 1) begin
        if (w_fire && w_addr < 2 && w_bm[b])
          ref_v0[(64*w_addr[0]+8*b) +: 8] <= w_data[8*b +: 8];
        if (aw_fire && aw_addr < 2 && aw_bm[b])
          ref_v0[(64*aw_addr[0]+8*b) +: 8] <= aw_data[8*b +: 8];
      end
      cover(w_fire && w_addr == 0 && w_bm == 8'h05);
      cover(aw_fire && aw_addr == 1 && aw_bm == 8'h80);
      cover(w_fire && w_addr == 2 && v0_full != 0);
      cover((&fire) && w_fire && aw_fire);
      cover((&fire) && $past(&fire) && (&valid));
    end
  end

  for (genvar p = 0; p < 4; p = p + 1) begin
    for (genvar q = p + 1; q < 4; q = q + 1) begin
      always @(posedge clock) if (!reset && fire[p] && fire[q] && bank(addr[p]) == bank(addr[q]))
        assert(addr[p] == addr[q]);
    end
    always @(posedge clock) if (!init && !$past(reset)) begin
      assert(valid[p] == $past(fire[p] || (valid[p] && !ready[p])));
      if ($past(valid[p] && !ready[p])) assert(data[p] == $past(data[p]));
      if ($past(fire[p] && w_fire && addr[p] == w_addr))
        for (integer b = 0; b < 8; b = b + 1)
          if ($past(w_bm[b])) assert(data[p][8*b +: 8] == $past(w_data[8*b +: 8]));
      if ($past(fire[p] && aw_fire && addr[p] == aw_addr))
        for (integer b = 0; b < 8; b = b + 1)
          if ($past(aw_bm[b])) assert(data[p][8*b +: 8] == $past(aw_data[8*b +: 8]));
    end
  end
endmodule
"""


def module_header(source: str, module: str) -> re.Match[str]:
    m = re.search(rf"\bmodule\s+{module}\s*(?:#\s*\([^()]*\)\s*)?\((.*?)\);", source, re.S)
    assert m is not None, f"Missing {module} port list"
    return m


def module_ports(source: str, module: str) -> list[tuple[str, str, str]]:
    ports: list[tuple[str, str, str]] = []
    cur_dir = ""
    cur_w = ""
    for port in module_header(source, module)[1].split(","):
        pm = re.fullmatch(r"\s*(?:(input|output)\s+)?(\[[^\]]+\]\s+)?(\w+)\s*", port)
        assert pm is not None, f"Unexpected {module} port declaration: {port!r}"
        direction, width, name = pm.groups()
        if direction:
            cur_dir = direction
            cur_w = (width or "").strip()
        ports.append((cur_dir, cur_w, name))
    return ports


def make_csr_wrapper(csr_sv: Path) -> str:
    # Auto-inspect DitDahA1Csr ports so any extra H-ext/interrupt inputs tie off cleanly
    ports = module_ports(csr_sv.read_text(), "DitDahA1Csr")
    driven = {
        "clock": "clock",
        "reset": "reset",
        "hartId": "4'd0",
        "readAddress": "readAddress",
        "write": "write",
        "writeAddress": "writeAddress",
        "writeData": "writeData",
        "fpDirty": "fpDirty",
        "fpFlags": "fpFlags",
        "vector_update_valid": "vupd_valid",
        "vector_update_writeVtypeVl": "vupd_vtypevl",
        "vector_update_nextVl": "vupd_vl",
        "vector_update_nextVtype": "vupd_vtype",
        "vector_update_writeVstart": "vupd_vstart_en",
        "vector_update_nextVstart": "vupd_vstart",
        "vector_update_setVxsat": "vupd_vxsat",
        "vector_update_setVsDirty": "vupd_vsdirty",
    }
    observed = {
        "readData", "legal", "privilege", "virtualMode", "fpEnabled",
        "vector_view_vstart", "vector_view_vxsat", "vector_view_vxrm",
        "vector_view_vl", "vector_view_vtype", "vector_view_vlenb",
        "vector_view_vsState", "vector_view_fsState", "vector_view_vectorEnabled",
        "vector_view_fpEnabled",
    }
    decls = []
    conns = []
    for d, w, name in ports:
        if d == "output":
            if name in observed:
                decls.append(f"  wire {w} {name};")
                conns.append(f".{name}({name})")
        else:
            val = driven.get(name, "'0")
            conns.append(f".{name}({val})")

    return f"""// SPDX-FileCopyrightText: 2026 Huang Rui <vowstar@gmail.com>
// SPDX-License-Identifier: MIT
module formal_vector_csr(
  input clock,
  input reset
);
  (* anyseq *) reg [11:0] readAddress, writeAddress;
  (* anyseq *) reg write;
  (* anyseq *) reg [63:0] writeData;
  (* anyseq *) reg fpDirty;
  (* anyseq *) reg [4:0] fpFlags;
  (* anyseq *) reg vupd_valid, vupd_vtypevl, vupd_vstart_en, vupd_vxsat, vupd_vsdirty;
  (* anyseq *) reg [9:0] vupd_vl;
  (* anyseq *) reg [63:0] vupd_vtype;
  (* anyseq *) reg [8:0] vupd_vstart;

  reg init = 1'b1;
  always @(posedge clock) init <= 1'b0;
  always @* begin
    if (init) assume(reset);
    else assume(!reset);
  end

{chr(10).join(decls)}

  DitDahA1Csr dut(
    {", ".join(conns)}
  );

  wire is_vec_csr = (readAddress == 12'h008) || (readAddress == 12'h009) ||
                    (readAddress == 12'h00a) || (readAddress == 12'h00f) ||
                    (readAddress == 12'hc20) || (readAddress == 12'hc21) ||
                    (readAddress == 12'hc22);
  wire is_ro_vec_write = write && !vupd_valid &&
                         ((writeAddress == 12'hc20) || (writeAddress == 12'hc21) || (writeAddress == 12'hc22));

  reg prev_ro_write;
  reg [9:0] prev_vl;
  reg [63:0] prev_vtype;

  always @(posedge clock) begin
    if (reset) begin
      prev_ro_write <= 1'b0;
      prev_vl <= 10'd0;
      prev_vtype <= 64'h8000000000000000;
    end else begin
      // 1. vlenb is constant 64 bytes (VLEN=512)
      assert(vector_view_vlenb == 16'd64);
      // 2. mstatus.VS == 0 strictly disables vector_view_vectorEnabled
      if (readAddress == 12'h300 && privilege == 2'd3 && !virtualMode && (readData[10:9] == 2'd0))
        assert(!vector_view_vectorEnabled);
      // 3. mstatus.SD == (FS==3 || VS==3)
      if (readAddress == 12'h300 && privilege == 2'd3 && !virtualMode)
        assert(readData[63] == ((readData[14:13] == 2'd3) || (readData[10:9] == 2'd3)));
      // 4. vsstatus.SD == (guestFS==3 || guestVS==3)
      if (readAddress == 12'h200 && privilege == 2'd3 && !virtualMode)
        assert(readData[63] == ((readData[14:13] == 2'd3) || (readData[10:9] == 2'd3)));
      // 5. vectorEnabled == 0 rejects ALL 7 vector CSR accesses
      if (is_vec_csr && !vector_view_vectorEnabled)
        assert(!legal);
      // 6. Read-only vector CSR writes (vl/vtype/vlenb) never modify vl or vtype
      if (prev_ro_write) begin
        assert(vector_view_vl == prev_vl);
        assert(vector_view_vtype == prev_vtype);
      end
      prev_ro_write <= is_ro_vec_write;
      prev_vl <= vector_view_vl;
      prev_vtype <= vector_view_vtype;

      cover(readAddress == 12'h300 && readData[63] && (readData[10:9] == 2'd3));
      cover(readAddress == 12'hc20 && !vector_view_vectorEnabled && !legal);
      cover(prev_ro_write && vector_view_vectorEnabled);
    end
  end
endmodule
"""


def make_lsu_wrapper(native: bool = False) -> str:
    lanes, vlen = (8, 512) if native else (1, 128)
    lane_ports = "\n".join(
        f"    .vrfRead_{l}_req_ready(vrfRead_req_ready[{l}]), .vrfRead_{l}_resp_valid(vrfRead_resp_valid[{l}]),\n"
        f"    .vrfRead_{l}_resp_bits_data(vrfRead_resp_data[{64*l} +: 64]), .vrfWrite_{l}_req_ready(vrfWrite_req_ready[{l}]),"
        for l in range(lanes)
    )
    native_ports = """
    .wideMem_request_bits_mask(wide_mask), .wideMem_request_bits_address(wide_address),
    .wideMem_request_bits_readLen(read_len), .wideMem_response_bits_last(wide_last),
    .wideMem_response_ready(wide_resp_ready),
    .wideMem_writeBeat_ready(wide_write_beat_ready),
    .preReadValid(pre_read_valid), .preReadData(pre_read_data),
    .storeBeatReq_ready(store_beat_req_ready),
    .storeBeatResp_valid(store_beat_resp_valid), .storeBeatResp_bits(store_beat_resp_bits),
    .laMode(1'b0), .laDisjointRef(64'd0), .laDisjointLen(3'd0),
    .translation_request_bits_address(request_va),""" if native else ""
    native_checks = """
  wire [6:0] first_line = wide_address[11:6];
  reg [11:0] page_offset;
  reg wide_pending, wide_pending_wr;
  reg [2:0] wide_pending_rem;
  always @(posedge clock) begin
    if (reset || flush) begin
      wide_pending <= 1'b0;
      wide_pending_wr <= 1'b0;
      wide_pending_rem <= 3'd0;
    end else begin
      if (wide_req_valid && wide_req_ready) begin
        wide_pending <= 1'b1;
        wide_pending_wr <= wide_req_write;
        wide_pending_rem <= read_len;
      end else if (wide_resp_valid && wide_resp_ready) begin
        if (wide_pending_wr || wide_pending_rem == 3'd0 || wide_last || wide_resp_fault)
          wide_pending <= 1'b0;
        else
          wide_pending_rem <= wide_pending_rem - 3'd1;
      end
    end
  end
  always @(posedge clock) if (xlat_req_valid && xlat_req_ready) page_offset <= request_va[11:0];
  always @* if (xlat_resp_valid && !xlat_resp_fault) assume(xlat_resp_addr[11:0] == page_offset);
  always @(posedge clock) if (!reset) begin
    if (wide_pending && resp_valid) assert(wide_resp_valid && wide_resp_ready);
    if (wide_req_valid) begin
      assert(!slow_req_valid && wide_address[5:0] == 0);
      assert(first_line + read_len < 64);
      if (wide_req_write) assert(wide_mask != 0 && read_len == 0);
    end
  end""" if native else ""
    return f"""// SPDX-FileCopyrightText: 2026 Huang Rui <vowstar@gmail.com>
// SPDX-License-Identifier: MIT
module formal_vector_lsu(
  input clock,
  input reset
);
  (* anyseq *) reg flush, storeAllowed;
  (* anyseq *) reg req_valid;
  (* anyseq *) reg [2:0] req_bits_tag;
  (* anyseq *) reg req_bits_isStore;
  (* anyseq *) reg [1:0] req_bits_mode;
  (* anyseq *) reg req_bits_fof, req_bits_wholeReg, req_bits_maskMem;
  (* anyseq *) reg [2:0] req_bits_nf;
  (* anyseq *) reg [1:0] req_bits_dataEew, req_bits_indexEew;
  (* anyseq *) reg req_bits_masked, req_bits_ta, req_bits_ma;
  (* anyseq *) reg [{vlen.bit_length()-1}:0] req_bits_vl;
  (* anyseq *) reg [{vlen.bit_length()-2}:0] req_bits_vstart;
  (* anyseq *) reg [4:0] req_bits_vd, req_bits_vs2;
  (* anyseq *) reg [63:0] req_bits_baseAddr, req_bits_stride;
  (* anyseq *) reg [{vlen-1}:0] req_bits_v0Mask;
  (* anyseq *) reg [1:0] req_bits_privilege;
  (* anyseq *) reg resp_ready;
  (* anyseq *) reg [{lanes-1}:0] vrfRead_req_ready, vrfRead_resp_valid, vrfWrite_req_ready;
  (* anyseq *) reg [{64*lanes-1}:0] vrfRead_resp_data;
  (* anyseq *) reg xlat_req_ready, xlat_resp_valid, xlat_resp_fault;
  (* anyseq *) reg [63:0] xlat_resp_addr, xlat_resp_cause;
  (* anyseq *) reg slow_req_ready, slow_resp_valid, slow_resp_fault;
  (* anyseq *) reg [63:0] slow_resp_data;
  (* anyseq *) reg wide_req_ready, wide_resp_valid, wide_resp_fault;
  (* anyseq *) reg [{64*lanes-1}:0] wide_resp_data;
  (* anyseq *) reg [7:0] wide_resp_tag;
  (* anyseq *) reg [127:0] pmp_cfg;
  (* anyseq *) reg [479:0] pmp_addr;
  (* anyseq *) reg [495:0] pmp_napot;
  (* anyseq *) reg [15:0] pmp_tor;
  (* anyseq *) reg pmp_active;
  (* anyseq *) reg wide_last;
  (* anyseq *) reg wide_write_beat_ready, pre_read_valid, store_beat_req_ready, store_beat_resp_valid;
  (* anyseq *) reg [{64*lanes-1}:0] pre_read_data, store_beat_resp_bits;
  wire [63:0] wide_mask, wide_address, request_va;
  wire [2:0] read_len;

  reg init = 1'b1;
  always @(posedge clock) init <= 1'b0;
  always @* begin
    if (init) assume(reset);
    else assume(!reset);
  end

  wire faultFree, req_ready, resp_valid, wide_resp_ready;
  wire slow_req_valid, slow_req_write;
  wire wide_req_valid, wide_req_write;
  wire xlat_req_valid;

  DitDahA1VectorLsu dut(
    .clock(clock), .reset(reset), .flush(flush), .storeAllowed(storeAllowed),
    .faultFree(faultFree), .req_ready(req_ready), .req_valid(req_valid),
    .req_bits_tag(req_bits_tag), .req_bits_isStore(req_bits_isStore),
    .req_bits_mode(req_bits_mode), .req_bits_fof(req_bits_fof),
    .req_bits_wholeReg(req_bits_wholeReg), .req_bits_maskMem(req_bits_maskMem),
    .req_bits_nf(req_bits_nf), .req_bits_dataEew(req_bits_dataEew),
    .req_bits_indexEew(req_bits_indexEew), .req_bits_masked(req_bits_masked),
    .req_bits_ta(req_bits_ta), .req_bits_ma(req_bits_ma),
    .req_bits_vl(req_bits_vl), .req_bits_vstart(req_bits_vstart),
    .req_bits_vd(req_bits_vd), .req_bits_vs2(req_bits_vs2),
    .req_bits_baseAddr(req_bits_baseAddr), .req_bits_stride(req_bits_stride),
    .req_bits_v0Mask(req_bits_v0Mask), .req_bits_privilege(req_bits_privilege),
    .resp_ready(resp_ready), .resp_valid(resp_valid),
{lane_ports}
{native_ports}
    .pmp_config({"pmp_cfg" if native else "128'd0"}), .pmp_address({"pmp_addr" if native else "480'd0"}),
    .pmp_napotMask({"pmp_napot" if native else "496'd0"}),
    .pmp_torNonempty({"pmp_tor" if native else "16'd0"}),
    .pmp_anyActive({"pmp_active" if native else "1'b0"}),
    .translation_request_ready(xlat_req_ready), .translation_request_valid(xlat_req_valid),
    .translation_response_valid(xlat_resp_valid), .tlbInvalidate(1'b0),
    .translation_response_bits_address(xlat_resp_addr),
    .translation_response_bits_fault(xlat_resp_fault),
    .translation_response_bits_cause(xlat_resp_cause),
    .wideMem_request_ready(wide_req_ready), .wideMem_request_valid(wide_req_valid),
    .wideMem_request_bits_write(wide_req_write),
    .wideMem_response_valid(wide_resp_valid),
    .wideMem_response_bits_data(wide_resp_data),
    .wideMem_response_bits_fault(wide_resp_fault),
    .wideMem_response_bits_tag(wide_resp_tag),
    .slowMem_request_ready(slow_req_ready), .slowMem_request_valid(slow_req_valid),
    .slowMem_request_bits_write(slow_req_write),
    .slowMem_response_valid(slow_resp_valid),
    .slowMem_response_bits_data(slow_resp_data),
    .slowMem_response_bits_fault(slow_resp_fault)
  );

{native_checks}
  reg zero_mask_active;
  always @(posedge clock) begin
    if (reset) begin
      zero_mask_active <= 1'b0;
    end else begin
      // Property 1: No store request ever fires without storeAllowed
      if (slow_req_valid && slow_req_write) assert(storeAllowed);
      if (wide_req_valid && wide_req_write) assert(storeAllowed);
      // Property 2: No external memory or translation request fires while flush is asserted
      if (flush) begin
        assert(!slow_req_valid);
        assert(!wide_req_valid);
        assert(!xlat_req_valid);
      end
      // Property 3: Masked request with v0Mask==0 issues ZERO bus or translation requests
      if (zero_mask_active) begin
        assert(!slow_req_valid);
        assert(!wide_req_valid);
        assert(!xlat_req_valid);
      end
      // Property 4: Single-in-flight contract (cannot accept new req while resp is valid)
      assert(!(req_ready && resp_valid));

      if (req_valid && req_ready && !flush) begin
        zero_mask_active <= req_bits_masked && !req_bits_wholeReg && !req_bits_maskMem && (req_bits_v0Mask == 0);
      end else if ((resp_valid && resp_ready) || flush) begin
        zero_mask_active <= 1'b0;
      end

      cover(slow_req_valid && slow_req_write && storeAllowed);
      cover(zero_mask_active && resp_valid);
    end
  end
endmodule
"""


def mutate_file(src: Path, dst: Path, old: str, new: str) -> Path:
    txt = src.read_text()
    assert old in txt, f"Mutation target not found in {src.name}: {old!r}"
    dst.write_text(txt.replace(old, new, 1))
    return dst


def make_vector_irq_wrapper(rtl_dir: Path, backend: str) -> str:
    vector = (rtl_dir / "DitDahA1VectorTop.sv").read_text()
    vector_header = module_header(vector, "DitDahA1VectorTop")[0]
    zero = "'0"
    tag_width = next(width for _, width, name in module_ports(vector, "DitDahA1VectorTop")
                     if name == "dispatch_bits_tag")
    vector_outputs = {
        "commit_bits_tag": "pending_tag",
        "idle": "!in_flight",
        "dispatch_ready": "!in_flight && !flush && ready",
        "commit_valid": "in_flight && (respond || stalled)",
        "commit_bits_fault": "stalled ? stalled_fault : fault",
        "commit_bits_cause": "64'd2",
        "commit_bits_setVsDirty": "!commit_bits_fault",
    }
    vector_assigns = "\n".join(
        f"  assign {name} = {vector_outputs.get(name, zero)};"
        for direction, _, name in module_ports(vector, "DitDahA1VectorTop") if direction == "output"
    )
    driven = {
        "clock": "clock", "reset": "reset", "interrupts_timer": "timer_irq",
        "instruction_valid": "send_instruction", "instruction_bits_count": "1",
        "instruction_bits_packets_0_pc": "64'h80000000",
        "instruction_bits_packets_0_length": "4",
        "instruction_bits_packets_0_instruction": "32'h02000057",  # vadd.vv v0, v0, v0
    }
    backend_pins = ",\n    ".join(
        f".{name}({driven.get(name, zero) if direction == 'input' else ''})"
        for direction, _, name in module_ports(backend, "DitDahA1Backend")
    )
    return f"""// SPDX-FileCopyrightText: 2026 Huang Rui <vowstar@gmail.com>
// SPDX-License-Identifier: MIT
{vector_header}
  (* anyseq *) reg ready, respond, fault;
  reg in_flight, stalled, stalled_fault;
  reg {tag_width} pending_tag;
{vector_assigns}

  // One accepted dispatch owns the unit until completion is accepted or flushed.
  always @(posedge clock) begin
    if (reset || flush) begin
      in_flight <= 1'b0;
      stalled <= 1'b0;
      stalled_fault <= 1'b0;
    end else begin
      if (dispatch_valid && dispatch_ready) begin
        in_flight <= 1'b1;
        pending_tag <= dispatch_bits_tag;
      end
      if (commit_valid && commit_ready) in_flight <= 1'b0;
      stalled <= commit_valid && !commit_ready;
      stalled_fault <= commit_bits_fault;
    end
  end
endmodule

module formal_vector_interrupt_retire(input clock, reset);
  (* anyseq *) reg timer_irq, send_instruction;
  reg init = 1'b1;
  always @(posedge clock) init <= 1'b0;
  always @* begin
    if (init) assume(reset);
    else assume(!reset);
  end

  DitDahA1Backend dut(
    {backend_pins}
  );
endmodule
"""


def make_vector_irq_stub(source: str, module: str, driven: dict[str, str], check: str = "") -> str:
    zero = "'0"
    outputs = "\n".join(
        f"  assign {name} = {driven.get(name, zero)};"
        for direction, _, name in module_ports(source, module) if direction == "output"
    )
    return f"""
{module_header(source, module)[0]}
{outputs}
{check}
endmodule
"""


def build_vector_irq_rtl(output: Path) -> Path:
    rtl_dir = output / "rtl"
    config = json.loads(Path("software/platform.json").read_text())
    config.update(enableVector=True, vectorVlen=128, vectorDlen=64, vectorMemBits=64,
                  floatingPointBits=64, enableUserMode=True, enableSupervisorMode=True,
                  enableInterrupts=True, enableM=False, enableTrace=False,
                  issueWidth=1, loadQueueEntries=1, pmpEntries=0)
    rtl_dir.mkdir(parents=True, exist_ok=True)
    config_path = rtl_dir / "input.json"
    config_path.write_text(json.dumps(config, indent=2) + "\n")
    subprocess.run(["build-ditdah-a1", "--top", "DitDahA1Backend", "--no-trace", "--config", str(config_path),
                    "--output", str(rtl_dir)], check=True, timeout=600)
    return rtl_dir


def prepare_vector_interrupt_retire(rtl_dir: Path, output: Path) -> list[tuple[str, Any]]:
    cfg = json.loads((rtl_dir / "ditdah_a1_config.json").read_text())["parameters"]
    assert all(cfg[key] for key in ("enableVector", "enableInterrupts", "enableSupervisorMode"))
    assert not cfg["enableJtag"], "VectorInterruptRetire requires a backend without debug"

    backend_sv = rtl_dir / "DitDahA1Backend.sv"
    backend = backend_sv.read_text()
    take_irq = re.search(r"\b(takeInterrupt(?:_layerCapture)?)\s*=\s*([^;]+);", backend)
    assert take_irq is not None, "Missing takeInterrupt assignment in DitDahA1Backend.sv"
    # Some configurations factor the shared entry condition out of takeInterrupt.
    shared = re.search(r"\b(takeAnyInterrupt(?:_layerCapture)?)\b", take_irq[2])
    if shared:
        take_irq = re.search(rf"\b({shared[1]})\s*=\s*([^;]+);", backend)
        assert take_irq is not None, "Missing shared interrupt entry condition"
    interrupt_eligible = "interruptEligible" if re.search(r"\binterruptEligible\b", backend) else "_csr_interruptPending"
    redirect_sig = "redirect_layerCapture" if re.search(r"\bredirect_layerCapture\b", backend) else "redirect_0"
    commit_valid_sig = (
        "commit_output_valid_layerCapture"
        if re.search(r"\bcommit_output_valid_layerCapture\b", backend)
        else "_commit_output_valid"
    )
    commit_fault_sig = (
        "_vector_commit_bits_fault"
        if re.search(r"\b_vector_commit_bits_fault\b", backend)
        else "vecCommitBits_fault"
    )
    disp_valid_sig = (
        "vector_dispatch_valid"
        if re.search(r"\bvector_dispatch_valid\b", backend)
        else "vecDispValid"
    )
    for sig in (commit_valid_sig, commit_fault_sig, disp_valid_sig, "commitConsume"):
        assert re.search(rf"\b{re.escape(sig)}\b", backend), f"Missing {sig} in DitDahA1Backend.sv"
    monitor = f"""
  wire vector_retired = {commit_valid_sig} && commitPackets_0_vector && !commitPackets_0_instruction_fault;
  reg vec_mutated_unretired;
  reg irq_waiting, irq_after_retire;
  reg [2:0] drain_cycles;
  always @(posedge clock) begin
    if (reset) begin
      vec_mutated_unretired <= 1'b0;
      irq_waiting <= 1'b0;
      irq_after_retire <= 1'b0;
      drain_cycles <= 0;
    end else begin
      if (vector_retired) vec_mutated_unretired <= 1'b0;
      if (commitConsume && !{commit_fault_sig}) begin
        assert(!vec_mutated_unretired || vector_retired);
        vec_mutated_unretired <= 1'b1;
      end
      if (vec_mutated_unretired) begin
        no_vector_flush: assert(!{take_irq[1]} && !{redirect_sig});
      end

      // Bound backend delay only. The abstract unit can take arbitrary time
      // before responding. Once ready, a blocked response keeps counting.
      if ({interrupt_eligible}) begin
        stop_dispatch: assert(!{disp_valid_sig} && !vecEnqueue);
        retire_with_irq: cover(commitConsume && !{commit_fault_sig});
      end
      if (!{interrupt_eligible} || {redirect_sig} || (!_vector_idle && !_vector_commit_valid))
        drain_cycles <= 0;
      else begin
        bounded_drain: assert(drain_cycles < 6);
        drain_cycles <= drain_cycles + 1'b1;
      end
      irq_waiting <= vec_mutated_unretired && {interrupt_eligible} && !vector_retired;
      irq_after_retire <= irq_waiting && vector_retired && {interrupt_eligible} && !{redirect_sig};
      irq_after_clean_retire: cover(irq_after_retire && !vec_mutated_unretired && {take_irq[1]});
      dispatch_during_retire: cover(vec_mutated_unretired && _vector_dispatch_ready && {disp_valid_sig} && !vecFlushReg);
    end
  end
"""
    instrumented = output / backend_sv.name
    instrumented.write_text(backend.replace("\nendmodule", monitor + "endmodule", 1))
    wrapper = make_vector_irq_wrapper(rtl_dir, backend)
    # Start in M-mode with VS enabled and abstract the CSR interrupt-eligibility output.
    wrapper += make_vector_irq_stub((rtl_dir / "DitDahA1Csr.sv").read_text(), "DitDahA1Csr", {
        "privilege": "2'd3", "dataPrivilege": "2'd3", "vector_view_vectorEnabled": "1'b1",
        "vector_view_vsState": "2'd2", "vector_view_vl": "1",
        "interruptPending": "interrupts_timer", "interruptCause": "64'h8000000000000007",
    })
    # The vector-only instruction stream never uses the scalar long-latency units.
    for module in ("DitDahA1Lsu", "DitDahA1MulDiv", "DitDahA1Fpu"):
        source = rtl_dir / f"{module}.sv"
        if source.is_file():
            wrapper += make_vector_irq_stub(source.read_text(), module, {"input_ready": "1'b1"},
                                            "  always @(posedge clock) if (!reset) assert(!input_valid);")
    svs = [
        rtl_dir / f"DitDahA1{module}.sv"
        for module in ("Decode", "Issue", "Execute", "Commit", "Gpr")
    ]
    top = "formal_vector_interrupt_retire"
    depth = 20
    # Firtool can inline vecInPipe and use stage counts directly for single issue.
    guard = re.search(
        r"\s*&\s*~(?:vecInPipe\b|\((?:result(?:Valid|Count)\s*&\s*resultPackets_0_vector\s*\|\s*)?"
        r"memory(?:Valid|Count)\s*&\s*memoryPackets_0_vector"
        r"(?:\s*\|\s*\w+\s*&\s*extraPackets_0_vector)?"
        r"\s*\|\s*commit(?:Valid|Count)\s*&\s*commitPackets_0_vector\s*\))",
        take_irq[2],
    )
    assert guard is not None, "Missing vecInPipe interrupt guard in DitDahA1Backend.sv"
    mutated = output / "mut_DitDahA1Backend.sv"
    mutate_file(instrumented, mutated, take_irq[0], take_irq[0].replace(guard[0], "", 1))
    return [
        ("vector_irq_prove", partial(run_sby, output, "vector_irq_prove", top, "prove", depth, [instrumented, *svs], wrapper)),
        ("vector_irq_cover", partial(run_sby, output, "vector_irq_cover", top, "cover", depth, [instrumented, *svs], wrapper)),
        ("vector_irq_neg", partial(run_sby, output, "vector_irq_neg", top, "bmc", depth, [mutated, *svs], wrapper,
                                   expect_pass=False, failed_assertion=f"{top}.dut.no_vector_flush")),
    ]


def run_vector_interrupt_retire(rtl_dir: Path, output: Path) -> list[dict[str, Any]]:
    return [fn() for _, fn in prepare_vector_interrupt_retire(rtl_dir, output)]


def check_vector_rows(rtl: Path, work: Path, mode: str) -> dict[str, Any]:
    """Check the real banked cache, including probe and writeback exclusion."""
    top = "DitDahA1DataCache"
    source = rtl / f"{top}.sv"
    text = source.read_text()
    negative = mode == "bmc"
    task = "row_neg_stale_store" if negative else "row_" + mode
    if negative:
        old = "rowStore = rowHit & request_write;"
        assert text.count(old) == 1
        text = text.replace(old, """
        rowStore = (rowHit || (row_cancel && request_wide &&
          state == 3'd1)) && request_write;""")
    checks = """
  wire checking = state == 3'd1 && request_wide;
  reg check_store;
  wire [127:0] incoming_data = {upper, request_data};
  reg [127:0] expected_data;
  always @(posedge clock) begin
    // The bridge owns the response until the lookup completes.
    if (upstream_request_valid && upstream_request_bits_wide) begin
      assume(row_ready);
      assume(upstream_request_bits_size == 4);
      assume(upstream_request_bits_address[3:0] == 0);
      assume(!upstream_request_bits_atomic);
      assume(!upstream_request_bits_fetch);
      assume(upstream_request_bits_cacheOperation == 0);
    end
    if (checking) assume(upstream_response_ready);
    check_store <= !reset && rowStore;
    for (integer i = 0; i < 16; i = i + 1)
      expected_data[8*i+:8] <= enables[i] ?
          incoming_data[8*i+:8] : row_data[8*i+:8];
    if (!reset) begin
      if (checking) begin
        row_response: assert(upstream_response_valid);
        row_abort: assert(!row_cancel || !row_hit);
        row_no_stale_store: assert(!writeEvent_valid ||
          (!row_cancel && row_hit && request_write));
        row_no_bypass: assert(!downstream_request_valid);
        if (rowStore) begin
          row_event: assert(writeEvent_valid && writeEvent_mask == enables);
          row_no_probe: assert(!probe_request_ready);
        end
      end
      if (check_store) begin
        row_pending: assert(commitValid);
        row_merge: assert({HIGH_DATA, commitData} == expected_data);
        row_mask_merge: assert(({HIGH_MASK, commitDirty} &
                                $past(enables)) == $past(enables));
      end
      row_abort_fill: assert(!row_cancel || !publish);
      row_exclusive: assert(!rowDrain || !dataRdEn);
      row_probe_wait: assert(!rowDrain || !probe_request_ready);
      row_load_hit: cover(row_hit && !request_write);
      row_write_hit: cover(rowStore && enables == 16'h0ff0);
      row_snoop: cover(rowDrain && probe_request_valid);
      row_irq_abort: cover(checking && row_cancel && request_write);
      row_fill_abort: cover(lineFilling && row_cancel &&
                            downstream_response_bits_last);
    end
  end
"""
    # Identify the two upper bank registers by their write port muxes.
    for name, port in (("HIGH_DATA", "data"), ("HIGH_MASK", "dirty")):
        matches = re.findall(
            rf"rowDrain\s*\?\s*(\w+)\s*:\s*{port}WriteVal", text)
        assert len(matches) == 1, (port, matches)
        checks = checks.replace(name, matches[0])
    assert text.count("endmodule") == 1
    design = text.replace("endmodule", checks + "endmodule")
    leaves = sorted(rtl.glob("data*.sv")) + sorted(rtl.glob("mem_*.sv"))
    result = run_slang_sby_task(
        work_dir=work, rtl_dir=rtl, top=top, tag=task, mode=mode,
        depth=20 if mode == "cover" else 5, expect_pass=not negative,
        include_safety=False, include_assume=False,
        mutated_files={source.name: design},
        rtl_files_override=[source, *leaves],
    )
    scope = {"prove": "unbounded", "cover": "cover",
             "bmc": "bounded(depth=5)"}[mode]
    return dict(result, task=task, solver="bitwuzla", scope=scope,
                passed=result["solver_status"] == "PASS",
                expect_pass=not negative, ok=True)


def main() -> None:
    parser = argparse.ArgumentParser()
    parser.add_argument("--rtl-128", type=Path, help="RTL dir for 128/64 config")
    parser.add_argument("--rtl-h", type=Path, help="RTL dir for H-ext + Vector 512/512 config")
    parser.add_argument("--output", type=Path, default=Path("result/vector-formal"))
    parser.add_argument("--jobs", type=int, default=None, help="Parallel worker limit (default: DITDAH_PARALLEL_SLOTS or auto)")
    selection = parser.add_mutually_exclusive_group()
    selection.add_argument("--groups", nargs="+", type=int, choices=range(1, 8))
    selection.add_argument("--only", choices=["vector-irq"])
    args = parser.parse_args()
    assert args.jobs is None or args.jobs >= 1
    groups = {7} if args.only == "vector-irq" else set(args.groups or range(1, 8))
    irq_rtl = args.rtl_128 or args.rtl_h
    if groups & {1, 2, 3, 4, 6} and args.rtl_128 is None:
        parser.error("the selected groups require --rtl-128")
    if 5 in groups and args.rtl_h is None:
        parser.error("VectorCsr requires --rtl-h")

    assert TOTAL_DIEL_ARCH_COUNT == 165
    args.output.mkdir(parents=True, exist_ok=True)
    summary_path = args.output / "summary.json"
    try:
        prior_estimates = {
            r["task"]: float(r.get("uncachedSeconds", r["seconds"]))
            for r in json.loads(summary_path.read_text()).get("tasks", [])
        }
    except (OSError, KeyError, ValueError, TypeError):
        prior_estimates = {}
    summary_path.unlink(missing_ok=True)

    wall_start = monotonic()
    tasks: dict[str, Task] = {}

    def add_task(name: str, fn: Any, parents: tuple[str, ...] = (), fallback: float = 10.0) -> None:
        if name in tasks:
            raise ValueError(f"Duplicate vector formal task {name}")
        estimate = prior_estimates.get(name, DEFAULT_ESTIMATES.get(name, fallback))
        tasks[name] = Task(fn, parents, estimate)

    # ------------------------------------------------------------------
    # 1. VectorZvktInt (139/139 DIEL opcodes): unbounded prove + cover + 1-cycle stall mutation
    # ------------------------------------------------------------------
    if 1 in groups:
        print(f"[1/7] VectorZvktInt ({INT_DIEL_ARCH_COUNT}/139 DIEL opcodes, {len(INT_DIEL_OP_IDS)} internal op IDs)", flush=True)
        int_sv = args.rtl_128 / "DitDahA1VectorInt.sv"
        int_wrap = make_int_zvkt_wrapper()
        add_task("zvkt_int_prove", partial(run_sby, args.output, "zvkt_int_prove", "formal_vector_zvkt_int", "prove", 6, [int_sv], int_wrap))
        add_task("zvkt_int_cover", partial(run_sby, args.output, "zvkt_int_cover", "formal_vector_zvkt_int", "cover", 6, [int_sv], int_wrap))
        mut_int = args.output / "mut_DitDahA1VectorInt.sv"
        int_txt = int_sv.read_text()
        m_irv = re.search(r"assign resp_valid = ([^;]+);", int_txt)
        assert m_irv is not None, "Could not locate resp_valid assignment in DitDahA1VectorInt.sv"
        mutate_file(
            int_sv,
            mut_int,
            m_irv.group(0),
            f"assign resp_valid = ({m_irv.group(1)}) & ~reqReg_vs1[0];",
        )
        add_task("zvkt_int_neg", partial(run_sby, args.output, "zvkt_int_neg", "formal_vector_zvkt_int", "bmc", 6, [mut_int], int_wrap, expect_pass=False))

    # ------------------------------------------------------------------
    # 2. VectorZvktPerm (24/24 DIEL opcodes: 14 fixed unbounded + 6 slide vl<=8 unbounded + full-vl slide/gather BMC + cover + neg)
    # ------------------------------------------------------------------
    if 2 in groups:
        print(f"[2/7] VectorZvktPerm ({PERM_DIEL_ARCH_COUNT}/24 DIEL opcodes)", flush=True)
        perm_sv = args.rtl_128 / "DitDahA1VectorPerm.sv"
        perm_fixed_ops = list(range(0, 8)) + list(range(15, 21))
        perm_slide_ops = list(range(21, 27))
        perm_gather_ops = [27, 28, 29, 30]
        perm_fixed_wrap = make_perm_zvkt_wrapper(perm_fixed_ops)
        perm_slide_u_wrap = make_perm_zvkt_wrapper(perm_slide_ops, max_vl=8)
        perm_slide_b_wrap = make_perm_zvkt_wrapper(perm_slide_ops)
        perm_gather_wrap = make_perm_zvkt_wrapper(perm_gather_ops)
        perm_all_wrap = make_perm_zvkt_wrapper(PERM_DIEL_OP_IDS)
        add_task("zvkt_perm_fixed_prove", partial(run_sby, args.output, "zvkt_perm_fixed_prove", "formal_vector_zvkt_perm", "prove", 10, [perm_sv], perm_fixed_wrap))
        add_task("zvkt_perm_slide_prove", partial(run_sby, args.output, "zvkt_perm_slide_prove", "formal_vector_zvkt_perm", "prove", 10, [perm_sv], perm_slide_u_wrap))
        add_task("zvkt_perm_slide_bmc", partial(run_sby, args.output, "zvkt_perm_slide_bmc", "formal_vector_zvkt_perm", "bmc", 20, [perm_sv], perm_slide_b_wrap))
        add_task("zvkt_perm_gather_bmc", partial(run_sby, args.output, "zvkt_perm_gather_bmc", "formal_vector_zvkt_perm", "bmc", 20, [perm_sv], perm_gather_wrap))
        add_task("zvkt_perm_cover", partial(run_sby, args.output, "zvkt_perm_cover", "formal_vector_zvkt_perm", "cover", 14, [perm_sv], perm_all_wrap))
        mut_perm = args.output / "mut_DitDahA1VectorPerm.sv"
        perm_txt = perm_sv.read_text()
        m_rv = re.search(r"assign resp_valid = ([^;]+);", perm_txt)
        assert m_rv is not None, "Could not locate resp_valid assignment in DitDahA1VectorPerm.sv"
        mutate_file(
            perm_sv,
            mut_perm,
            m_rv.group(0),
            f"assign resp_valid = ({m_rv.group(1)}) & ~reqBuf_scalar[0];",
        )
        add_task("zvkt_perm_neg", partial(run_sby, args.output, "zvkt_perm_neg", "formal_vector_zvkt_perm", "bmc", 10, [mut_perm], perm_all_wrap, expect_pass=False))

    # ------------------------------------------------------------------
    # 3. VectorZvktFpSlide (2/2 DIEL vfslide1{up,down}.vf opcodes): prove + cover + mutation
    # ------------------------------------------------------------------
    if 3 in groups:
        print(f"[3/7] VectorZvktFpSlide ({FP_SLIDE_DIEL_ARCH_COUNT}/2 DIEL opcodes)", flush=True)
        # Sound idle stubs for units unused by vfslide1{up,down}.vf (each asserts !req_valid)
        fpu_stub = args.output / "DitDahA1VectorFpu_stub.sv"
        fpu_stub.write_text("""module DitDahA1VectorFpu #(parameter ZVFHMIN = 1, ZVFH = 0, ZVFBFMIN = 0, ZVFBFWMA = 0)(
  input clock, reset, flush,
  output req_ready, input req_valid,
  input [3:0] req_bits_tag, input [5:0] req_bits_op, input [1:0] req_bits_sew, input [2:0] req_bits_frm,
  input req_bits_widening, req_bits_narrowing, req_bits_masked,
  input [63:0] req_bits_vs1, req_bits_vs2, req_bits_vs2Hi, req_bits_vd,
  input [3:0] req_bits_mask, req_bits_elemActive, input [7:0] req_bits_byteMask, req_bits_byteMaskHi,
  input resp_ready, output resp_valid,
  output [3:0] resp_bits_tag, output [63:0] resp_bits_result, resp_bits_resultHi,
  output [3:0] resp_bits_maskResult, output [7:0] resp_bits_byteMask, resp_bits_byteMaskHi,
  output [4:0] resp_bits_fflags
);
  assign req_ready = 1'b1; assign resp_valid = 1'b0;
  assign resp_bits_tag = 4'd0; assign resp_bits_result = 64'd0; assign resp_bits_resultHi = 64'd0;
  assign resp_bits_maskResult = 4'd0; assign resp_bits_byteMask = 8'd0; assign resp_bits_byteMaskHi = 8'd0;
  assign resp_bits_fflags = 5'd0;
endmodule
""")
        int_stub = args.output / "DitDahA1VectorInt_stub.sv"
        int_stub.write_text("""module DitDahA1VectorInt(
  input clock, reset, flush,
  output req_ready, input req_valid,
  input [3:0] req_bits_tag, input [6:0] req_bits_op, input [1:0] req_bits_sew, req_bits_vxrm,
  input req_bits_signed, req_bits_widening, req_bits_narrowing, req_bits_masked, req_bits_carryMask,
  input [63:0] req_bits_vs1, req_bits_vs2, req_bits_vs2Hi, req_bits_vd,
  input [7:0] req_bits_mask, req_bits_activeMask,
  input resp_ready, output resp_valid,
  output [3:0] resp_bits_tag, output [63:0] resp_bits_result, resp_bits_resultHi,
  output [7:0] resp_bits_maskResult, resp_bits_byteMask, resp_bits_byteMaskHi,
  output resp_bits_vxsat
);
  assign req_ready = 1'b1; assign resp_valid = 1'b0;
  assign resp_bits_tag = 4'd0; assign resp_bits_result = 64'd0; assign resp_bits_resultHi = 64'd0;
  assign resp_bits_maskResult = 8'd0; assign resp_bits_byteMask = 8'd0; assign resp_bits_byteMaskHi = 8'd0;
  assign resp_bits_vxsat = 1'b0;
  always @(posedge clock) if (!reset) assert(!req_valid);
endmodule
""")
        perm_stub = args.output / "DitDahA1VectorPerm_stub.sv"
        perm_stub.write_text("""module DitDahA1VectorPerm(
  input clock, reset, flush,
  output req_ready, input req_valid,
  input [2:0] req_bits_tag, input [5:0] req_bits_op, input [1:0] req_bits_sew,
  input [2:0] req_bits_lmul, req_bits_frm,
  input req_bits_widening, req_bits_ordered, req_bits_masked, req_bits_ta, req_bits_ma,
  input [7:0] req_bits_vl, input [6:0] req_bits_vstart,
  input [4:0] req_bits_vs1, req_bits_vs2, req_bits_vd,
  input [63:0] req_bits_scalar, input [127:0] req_bits_v0Mask,
  input resp_ready, output resp_valid,
  output [2:0] resp_bits_tag, output resp_bits_hasScalar, output [63:0] resp_bits_scalarResult,
  output [4:0] resp_bits_fflags, output resp_bits_setVsDirty, resp_bits_fault,
  output [63:0] resp_bits_cause, resp_bits_tval,
  input vrfRead_0_req_ready, output vrfRead_0_req_valid, output [5:0] vrfRead_0_req_bits_addr,
  output vrfRead_0_resp_ready, input vrfRead_0_resp_valid, input [63:0] vrfRead_0_resp_bits_data,
  input vrfWrite_0_req_ready, output vrfWrite_0_req_valid, output [5:0] vrfWrite_0_req_bits_addr,
  output [63:0] vrfWrite_0_req_bits_data, output [7:0] vrfWrite_0_req_bits_byteMask,
  input fpRedReq_ready, output fpRedReq_valid, output [3:0] fpRedReq_bits_tag,
  output [5:0] fpRedReq_bits_op, output [1:0] fpRedReq_bits_sew, output [2:0] fpRedReq_bits_frm,
  output fpRedReq_bits_widening, fpRedReq_bits_narrowing, fpRedReq_bits_masked,
  output [63:0] fpRedReq_bits_vs1, fpRedReq_bits_vs2, fpRedReq_bits_vs2Hi, fpRedReq_bits_vd,
  output [3:0] fpRedReq_bits_mask, fpRedReq_bits_elemActive,
  output [7:0] fpRedReq_bits_byteMask, fpRedReq_bits_byteMaskHi,
  output fpRedResp_ready, input fpRedResp_valid, input [3:0] fpRedResp_bits_tag,
  input [63:0] fpRedResp_bits_result, fpRedResp_bits_resultHi,
  input [3:0] fpRedResp_bits_maskResult, input [7:0] fpRedResp_bits_byteMask, fpRedResp_bits_byteMaskHi,
  input [4:0] fpRedResp_bits_fflags, output readIdle
);
  assign req_ready = 1'b1; assign resp_valid = 1'b0; assign readIdle = 1'b1;
  assign resp_bits_tag = 3'd0; assign resp_bits_hasScalar = 1'b0; assign resp_bits_scalarResult = 64'd0;
  assign resp_bits_fflags = 5'd0; assign resp_bits_setVsDirty = 1'b0; assign resp_bits_fault = 1'b0;
  assign resp_bits_cause = 64'd0; assign resp_bits_tval = 64'd0;
  assign vrfRead_0_req_valid = 1'b0; assign vrfRead_0_req_bits_addr = 6'd0; assign vrfRead_0_resp_ready = 1'b1;
  assign vrfWrite_0_req_valid = 1'b0; assign vrfWrite_0_req_bits_addr = 6'd0;
  assign vrfWrite_0_req_bits_data = 64'd0; assign vrfWrite_0_req_bits_byteMask = 8'd0;
  assign fpRedReq_valid = 1'b0; assign fpRedReq_bits_tag = 4'd0; assign fpRedReq_bits_op = 6'd0;
  assign fpRedReq_bits_sew = 2'd0; assign fpRedReq_bits_frm = 3'd0;
  assign fpRedReq_bits_widening = 1'b0; assign fpRedReq_bits_narrowing = 1'b0; assign fpRedReq_bits_masked = 1'b0;
  assign fpRedReq_bits_vs1 = 64'd0; assign fpRedReq_bits_vs2 = 64'd0;
  assign fpRedReq_bits_vs2Hi = 64'd0; assign fpRedReq_bits_vd = 64'd0;
  assign fpRedReq_bits_mask = 4'd0; assign fpRedReq_bits_elemActive = 4'd0;
  assign fpRedReq_bits_byteMask = 8'd0; assign fpRedReq_bits_byteMaskHi = 8'd0;
  assign fpRedResp_ready = 1'b1;
  always @(posedge clock) if (!reset) assert(!req_valid);
endmodule
""")
        lsu_stub = args.output / "DitDahA1VectorLsu_stub.sv"
        lsu_stub.write_text("""module DitDahA1VectorLsu(
  input clock, reset, flush, storeAllowed,
  output faultFree, req_ready, input req_valid,
  input [2:0] req_bits_tag, input req_bits_isStore, input [1:0] req_bits_mode,
  input req_bits_fof, req_bits_wholeReg, req_bits_maskMem, input [2:0] req_bits_nf,
  input [1:0] req_bits_dataEew, req_bits_indexEew, input req_bits_masked, req_bits_ta, req_bits_ma,
  input [7:0] req_bits_vl, input [6:0] req_bits_vstart, input [4:0] req_bits_vd, req_bits_vs2,
  input [63:0] req_bits_baseAddr, req_bits_stride, input [127:0] req_bits_v0Mask, input [1:0] req_bits_privilege,
  input resp_ready, output resp_valid,
  output [2:0] resp_bits_tag, output resp_bits_fofTruncated, output [7:0] resp_bits_newVl,
  output [6:0] resp_bits_nextVstart, output resp_bits_setVsDirty, resp_bits_fault,
  output [63:0] resp_bits_cause, resp_bits_tval,
  input vrfRead_0_req_ready, output vrfRead_0_req_valid, output [5:0] vrfRead_0_req_bits_addr,
  output vrfRead_0_resp_ready, input vrfRead_0_resp_valid, input [63:0] vrfRead_0_resp_bits_data,
  input vrfWrite_0_req_ready, output vrfWrite_0_req_valid, output [5:0] vrfWrite_0_req_bits_addr,
  output [63:0] vrfWrite_0_req_bits_data, output [7:0] vrfWrite_0_req_bits_byteMask,
  input [127:0] pmp_config, input [479:0] pmp_address,
  input [495:0] pmp_napotMask, input [15:0] pmp_torNonempty, input pmp_anyActive,
  input translation_request_ready, output translation_request_valid,
  output [63:0] translation_request_bits_address, output [1:0] translation_request_bits_privilege,
  output translation_request_bits_fetch, translation_request_bits_write, translation_request_bits_atomic,
  output translation_response_ready, input translation_response_valid,
  input [63:0] translation_response_bits_address, input translation_response_bits_fault,
  input [63:0] translation_response_bits_cause,
  input tlbInvalidate,
  input wideMem_request_ready, output wideMem_request_valid,
  output [63:0] wideMem_request_bits_address, wideMem_request_bits_data,
  output [7:0] wideMem_request_bits_mask, output wideMem_request_bits_write,
  output [7:0] wideMem_request_bits_tag, output wideMem_request_bits_privileged,
  output wideMem_response_ready, input wideMem_response_valid,
  input [63:0] wideMem_response_bits_data, input wideMem_response_bits_fault,
  input [7:0] wideMem_response_bits_tag,
  input slowMem_request_ready, output slowMem_request_valid,
  output [1:0] slowMem_request_bits_cacheOperation,
  output [63:0] slowMem_request_bits_address, slowMem_request_bits_data,
  output [2:0] slowMem_request_bits_size, output [7:0] slowMem_request_bits_mask, slowMem_request_bits_tag,
  output slowMem_request_bits_write, slowMem_request_bits_fetch, slowMem_request_bits_privileged,
  output slowMem_request_bits_atomic, output [4:0] slowMem_request_bits_atomicOperation,
  output slowMem_request_bits_scEligible, output [2:0] slowMem_request_bits_refillSize,
  output slowMem_response_ready, input slowMem_response_valid,
  input [63:0] slowMem_response_bits_data, input slowMem_response_bits_fault,
  input [7:0] slowMem_response_bits_tag, input slowMem_response_bits_last,
  output [5:0] fastWrAddr, output fastWrBurst
);
  assign faultFree = 1'b0; assign req_ready = 1'b1; assign resp_valid = 1'b0;
  assign resp_bits_tag = 3'd0; assign resp_bits_fofTruncated = 1'b0; assign resp_bits_newVl = 8'd0;
  assign resp_bits_nextVstart = 7'd0; assign resp_bits_setVsDirty = 1'b0; assign resp_bits_fault = 1'b0;
  assign resp_bits_cause = 64'd0; assign resp_bits_tval = 64'd0;
  assign vrfRead_0_req_valid = 1'b0; assign vrfRead_0_req_bits_addr = 6'd0; assign vrfRead_0_resp_ready = 1'b1;
  assign vrfWrite_0_req_valid = 1'b0; assign vrfWrite_0_req_bits_addr = 6'd0;
  assign vrfWrite_0_req_bits_data = 64'd0; assign vrfWrite_0_req_bits_byteMask = 8'd0;
  assign translation_request_valid = 1'b0; assign translation_request_bits_address = 64'd0;
  assign translation_request_bits_privilege = 2'd0; assign translation_request_bits_fetch = 1'b0;
  assign translation_request_bits_write = 1'b0; assign translation_request_bits_atomic = 1'b0;
  assign translation_response_ready = 1'b1;
  assign wideMem_request_valid = 1'b0; assign wideMem_request_bits_address = 64'd0;
  assign wideMem_request_bits_data = 64'd0; assign wideMem_request_bits_mask = 8'd0;
  assign wideMem_request_bits_write = 1'b0; assign wideMem_request_bits_tag = 8'd0;
  assign wideMem_request_bits_privileged = 1'b0; assign wideMem_response_ready = 1'b1;
  assign slowMem_request_valid = 1'b0; assign slowMem_request_bits_cacheOperation = 2'd0;
  assign slowMem_request_bits_address = 64'd0; assign slowMem_request_bits_data = 64'd0;
  assign slowMem_request_bits_size = 3'd0; assign slowMem_request_bits_mask = 8'd0;
  assign slowMem_request_bits_tag = 8'd0; assign slowMem_request_bits_write = 1'b0;
  assign slowMem_request_bits_fetch = 1'b0; assign slowMem_request_bits_privileged = 1'b0;
  assign slowMem_request_bits_atomic = 1'b0; assign slowMem_request_bits_atomicOperation = 5'd0;
  assign slowMem_request_bits_scEligible = 1'b0; assign slowMem_request_bits_refillSize = 3'd0;
  assign slowMem_response_ready = 1'b1; assign fastWrAddr = 6'd0; assign fastWrBurst = 1'b0;
  always @(posedge clock) if (!reset) assert(!req_valid);
endmodule
""")
        top_svs = [
            args.rtl_128 / "DitDahA1VectorTop.sv",
            args.rtl_128 / "DitDahA1VectorVrf.sv",
            int_stub,
            args.rtl_128 / "DitDahA1VectorFp.sv",
            perm_stub,
            lsu_stub,
            fpu_stub,
            *sorted(args.rtl_128.glob("vrf_l*.sv")),
        ]
        ind_top, ind_vrf, ind_sram, ind_w = instrument_fpslide_inductive(args.rtl_128, args.output)
        prove_svs = [
            ind_top,
            ind_vrf,
            int_stub,
            args.rtl_128 / "DitDahA1VectorFp.sv",
            perm_stub,
            lsu_stub,
            fpu_stub,
            ind_sram,
        ]
        fpslide_prove_wrap = make_fp_slide1_zvkt_wrapper(inductive_width=ind_w)
        fpslide_wrap = make_fp_slide1_zvkt_wrapper()
        prove_engine = "smtbmc bitwuzla" if shutil.which("bitwuzla") else None
        add_task(
            "zvkt_fpslide_prove",
            partial(
                run_sby,
                args.output,
                "zvkt_fpslide_prove",
                "formal_vector_zvkt_fpslide",
                "prove",
                2 if prove_engine else 16,
                prove_svs,
                fpslide_prove_wrap,
                engine_override=prove_engine,
            ),
        )
        add_task("zvkt_fpslide_cover", partial(run_sby, args.output, "zvkt_fpslide_cover", "formal_vector_zvkt_fpslide", "cover", 16, top_svs, fpslide_wrap))
        mut_top = args.output / "mut_DitDahA1VectorTop.sv"
        top_txt = (args.rtl_128 / "DitDahA1VectorTop.sv").read_text()
        m_cv = re.search(r"assign commit_valid = ([^;]+);", top_txt)
        assert m_cv is not None, "Could not locate commit_valid assignment in DitDahA1VectorTop.sv"
        mutate_file(
            args.rtl_128 / "DitDahA1VectorTop.sv",
            mut_top,
            m_cv.group(0),
            f"assign commit_valid = ({m_cv.group(1)}) & ~disp_scalar1[0];",
        )
        add_task(
            "zvkt_fpslide_neg",
            partial(run_sby, args.output, "zvkt_fpslide_neg", "formal_vector_zvkt_fpslide", "bmc", 16, [mut_top, *top_svs[1:]], fpslide_wrap, expect_pass=False),
        )

    # ------------------------------------------------------------------
    # 4. VectorVrf (byte-mask isolation, v0Full shadow consistency, conflict safety)
    # ------------------------------------------------------------------
    if 4 in groups:
        print("[4/7] VectorVrf (byte-mask isolation, v0 shadow, RW conflict)", flush=True)
        vrf_svs = [args.rtl_128 / "DitDahA1VectorVrf.sv", *sorted(args.rtl_128.glob("vrf_l*.sv"))]
        vrf_wrap = make_vrf_wrapper()
        add_task("vrf_prove", partial(run_sby, args.output, "vrf_prove", "formal_vector_vrf", "prove", 6, vrf_svs, vrf_wrap))
        add_task("vrf_cover", partial(run_sby, args.output, "vrf_cover", "formal_vector_vrf", "cover", 6, vrf_svs, vrf_wrap))
        mut_vrf = args.output / "mut_DitDahA1VectorVrf.sv"
        vrf_txt = (args.rtl_128 / "DitDahA1VectorVrf.sv").read_text()
        m_v0 = re.search(r"assign v0Full\s*=\s*([^;]+);", vrf_txt, re.S)
        assert m_v0 is not None
        mutate_file(
            args.rtl_128 / "DitDahA1VectorVrf.sv",
            mut_vrf,
            m_v0.group(0),
            f"assign v0Full = ({m_v0.group(1)}) ^ 128'h1;",
        )
        add_task("vrf_neg", partial(run_sby, args.output, "vrf_neg", "formal_vector_vrf", "bmc", 4, [mut_vrf, *vrf_svs[1:]], vrf_wrap, expect_pass=False))

    # ------------------------------------------------------------------
    # 5. VectorCsr (mstatus/vsstatus SD, dual VS gating, RO CSR rejection, misa.V)
    # ------------------------------------------------------------------
    if 5 in groups:
        print("[5/7] VectorCsr (SD, H-ext dual VS gating, RO CSR rejection, misa.V)", flush=True)
        csr_sv = args.rtl_h / "DitDahA1Csr.sv"
        csr_wrap = make_csr_wrapper(csr_sv)
        add_task("csr_prove", partial(run_sby, args.output, "csr_prove", "formal_vector_csr", "prove", 6, [csr_sv], csr_wrap))
        add_task("csr_cover", partial(run_sby, args.output, "csr_cover", "formal_vector_csr", "cover", 6, [csr_sv], csr_wrap))
        mut_csr = args.output / "mut_DitDahA1Csr.sv"
        csr_txt = csr_sv.read_text()
        m_ve = re.search(r"assign vector_view_vectorEnabled = ([^;]+);", csr_txt)
        assert m_ve is not None
        mutate_file(
            csr_sv,
            mut_csr,
            m_ve.group(0),
            "assign vector_view_vectorEnabled = 1'b1;",
        )
        add_task("csr_neg", partial(run_sby, args.output, "csr_neg", "formal_vector_csr", "bmc", 4, [mut_csr], csr_wrap, expect_pass=False))

    # ------------------------------------------------------------------
    # 6. VectorLsu (storeAllowed gating, flush suppression, zero-mask zero-bus)
    # ------------------------------------------------------------------
    if 6 in groups:
        print("[6/7] VectorLsu (storeAllowed gating, flush suppression, zero-mask zero-bus)", flush=True)
        lsu_svs = [args.rtl_128 / "DitDahA1VectorLsu.sv", args.rtl_128 / "DitDahA1Pmp.sv"]
        lsu_wrap = make_lsu_wrapper()
        add_task("lsu_prove", partial(run_sby, args.output, "lsu_prove", "formal_vector_lsu", "prove", 8, lsu_svs, lsu_wrap))
        add_task("lsu_cover", partial(run_sby, args.output, "lsu_cover", "formal_vector_lsu", "cover", 15, lsu_svs, lsu_wrap))
        cfg = json.loads((args.rtl_128 / "ditdah_a1_config.json").read_text())["parameters"]
        # Pair the writeback data cache with a registered fetch path.
        # Uncached fetch feeds the probe set back through the data response.
        cfg.update(vectorVlen=512, vectorDlen=512, vectorMemBits=512, axiDataBits=512,
                   iCacheBytes=8192,
                   hartCount=1, issueWidth=3, dCacheBytes=8192, dCacheWays=2, dCacheWriteback=True,
                   dCacheRefillBytes=64, loadQueueEntries=2, fabricReadSlots=2)
        cfg_path = args.output / "native_config.json"
        cfg_path.write_text(json.dumps(cfg))
        wide_rtl = args.output / "native_rtl"

        def build_native_rtl() -> dict[str, Any]:
            build_start = perf_counter()
            subprocess.run(["build-ditdah-a1", "--no-trace", "--formal-layers", "--config", str(cfg_path),
                            "--output", str(wide_rtl)], check=True)
            return {"build": "native_rtl", "seconds": perf_counter() - build_start}

        add_task("native_rtl_build", build_native_rtl)
        row_rtl = args.output / "row_rtl"

        def build_row_rtl() -> dict[str, Any]:
            params = dict(cfg, vectorVlen=128, vectorDlen=128,
                          vectorMemBits=128, axiDataBits=128,
                          dCacheBytes=32768, dCacheWays=4,
                          dCacheWriteAllocate=True, loadQueueEntries=1,
                          dCacheMshrs=1)
            path = args.output / "row_config.json"
            path.write_text(json.dumps(params))
            subprocess.run(["build-ditdah-a1", "--no-trace", "--config",
                            str(path), "--output", str(row_rtl)], check=True)
            return {"build": "row_rtl"}

        add_task("row_rtl_build", build_row_rtl)
        for mode in ("prove", "cover", "bmc"):
            name = "row_neg_stale_store" if mode == "bmc" else "row_" + mode
            add_task(name, partial(check_vector_rows, row_rtl,
                                   args.output, mode),
                     parents=("row_rtl_build",))
        native_lsu_wrap = make_lsu_wrapper(native=True)

        def run_native_lsu() -> dict[str, Any]:
            return run_sby(args.output, "native_lsu_prove", "formal_vector_lsu", "prove", 12,
                           [wide_rtl / src.name for src in lsu_svs], native_lsu_wrap, timeout=900)

        add_task("native_lsu_prove", run_native_lsu, parents=("native_rtl_build",))

        def run_native_lsu_neg_bypass() -> dict[str, Any]:
            src = wide_rtl / "DitDahA1VectorLsu.sv"
            mut = args.output / "mut_native_lsu_bypass.sv"
            txt = src.read_text()
            m_fb = re.search(r"wire\s+fastRespBypass(?:_layerCapture)?\s*=[^;]+;", txt)
            assert m_fb is not None
            mut_block, n_sub = re.subn(r"\s*&\s*wideMem_response_ready(?:_\d+)?\b", "", m_fb.group(0), count=1)
            assert n_sub == 1, f"wideMem_response_ready not found in: {m_fb.group(0)}"
            mut.write_text(txt.replace(m_fb.group(0), mut_block, 1))
            return run_sby(args.output, "native_lsu_neg_bypass", "formal_vector_lsu", "bmc", 24,
                           [mut, wide_rtl / "DitDahA1Pmp.sv"], native_lsu_wrap, expect_pass=False)

        add_task("native_lsu_neg_bypass", run_native_lsu_neg_bypass, parents=("native_rtl_build",))

        def make_vtop_stubs(tag: str, design: str) -> tuple[list[Path], str]:
            # Give each instance independent primary inputs. An undriven
            # register can lower to X, allowing inconsistent values at
            # different consumers of the very same ready or valid signal.
            stub_dir = args.output / "vtop_ctrl_stubs" / tag
            ports = []
            stub_dir.mkdir(parents=True, exist_ok=True)
            stubs: list[Path] = []
            for mod in ("DitDahA1VectorInt", "DitDahA1VectorFp", "DitDahA1VectorPerm", "DitDahA1VectorLsu", "DitDahA1VectorVrf"):
                src_p = wide_rtl / f"{mod}.sv"
                if not src_p.exists():
                    continue
                hdr = module_header(src_p.read_text(), mod).group(0)
                outs = [
                    (width, name)
                    for direction, width, name in module_ports(src_p.read_text(), mod)
                    if direction == "output"
                ]
                offset = 0
                lines = []
                for width, name in outs:
                    bits = int(width[1:-3]) + 1 if width else 1
                    if name == "resp_bits_tag" and mod in ("DitDahA1VectorPerm", "DitDahA1VectorLsu"):
                        # These engines have one active request. Completion
                        # must return its accepted tag, including after stalls.
                        lines.extend([
                            f"  reg {width} saved_tag;",
                            "  always @(posedge clock) if (req_valid && req_ready) saved_tag <= req_bits_tag;",
                            "  assign resp_bits_tag = saved_tag;",
                        ])
                        continue
                    lines.append(f"  assign {name} = symbolic[{offset} +: {bits}];")
                    offset += bits
                body = "\n".join(lines)
                hdr = hdr[:-2] + f", input [{offset - 1}:0] symbolic);"
                instances = re.findall(rf"^  {mod} (\w+) \(", design, re.M)
                assert instances, mod
                for inst in instances:
                    ports.append(f"input [{offset - 1}:0] symbolic_{inst}")
                    marker = f"  {mod} {inst} ("
                    design = design.replace(marker, marker + f"\n    .symbolic(symbolic_{inst}),", 1)
                out_p = stub_dir / f"{mod}.sv"
                out_p.write_text(f"{hdr}\n{body}\nendmodule\n")
                stubs.append(out_p)
            header = module_header(design, "DitDahA1VectorTop").group(0)
            extended = header[:-2] + ",\n  " + ",\n  ".join(ports) + "\n);"
            return stubs, design.replace(header, extended, 1)

        def run_vtop_ctrl(tag: str, mut_fn: Any = None, expect_pass: bool = True, depth: int = 8) -> dict[str, Any]:
            design = (wide_rtl / "DitDahA1VectorTop.sv").read_text()
            if mut_fn is not None:
                mutated = mut_fn(design)
                assert mutated != design, f"Mutation {tag} had no effect"
                design = mutated
            stubs, design = make_vtop_stubs(tag, design)
            res = run_slang_sby_task(
                work_dir=args.output / "vtop_ctrl_slang",
                rtl_dir=wide_rtl,
                top="DitDahA1VectorTop",
                tag=tag,
                mode="bmc",
                depth=depth,
                expect_pass=expect_pass,
                top_only=True,
                rtl_files_override=[wide_rtl / "DitDahA1VectorTop.sv", *stubs],
                mutated_files={"DitDahA1VectorTop.sv": design},
            )
            return {
                "task": tag,
                "mode": "bmc",
                "depth": depth,
                "expect_pass": expect_pass,
                "ok": True,
                "seconds": res["seconds"],
                "uncachedSeconds": res["uncachedSeconds"],
                "engine": res["engine"],
                "solver": "bitwuzla",
                "solver_status": res["solver_status"],
                "phases": res["phases"],
                "cache": res["cache"],
            }

        add_task("vtop_ctrl_bmc", partial(run_vtop_ctrl, "vtop_ctrl_bmc", None, True, 9), parents=("native_rtl_build",))
        add_task(
            "vtop_ctrl_neg_fault",
            partial(run_vtop_ctrl, "vtop_ctrl_neg_fault", lambda s: s.replace("& ~blockLaunchOnFault", ""), False, 6),
            parents=("native_rtl_build",),
        )
        add_task(
            "vtop_ctrl_neg_r2",
            partial(
                run_vtop_ctrl,
                "vtop_ctrl_neg_r2",
                lambda s: s.replace("& ~decPopQ;", ";", 1),
                False,
                9,
            ),
            parents=("native_rtl_build",),
        )
        add_task(
            "vtop_ctrl_neg_prelsu",
            partial(
                run_vtop_ctrl,
                "vtop_ctrl_neg_prelsu",
                lambda s: re.sub(
                    r"assign\s+sqPreLsuBusyOut\s*=[^;]+;",
                    "assign sqPreLsuBusyOut = sqBusyOut;",
                    s,
                    count=1,
                ),
                False,
                9,
            ),
            parents=("native_rtl_build",),
        )

        def run_native_unit(unit: str, leaf_glob: str | None, mode: str) -> dict[str, Any]:
            leaves = sorted(wide_rtl.glob(leaf_glob)) if leaf_glob else []
            instrumented = {}
            if unit == "DitDahA1DataCache":
                # Strengthen induction with proved invariants. In this
                # two-MSHR configuration only reads can be parked, and
                # a stalled offer must have a live owner across a swap.
                invariants = """
  always @(posedge clock) begin
    if (!reset && parkedValid) begin
      cache_parked_read: assert(!parked_request_write);
      cache_parallel_read: assert(!request_write && !acquiring);
      cache_busy: assert(state != 0);
    end
    if (!reset && offered) begin
      cache_offer_owner: assert((parkedValid && offerTag == parked_request_tag && !parked_draining)
         || (offerTag == request_tag && state == 3));
    end
  end
"""
                source = wide_rtl / f"{unit}.sv"
                design = source.read_text()
                assert design.count("endmodule") == 1
                instrumented[source.name] = design.replace("endmodule", invariants + "endmodule")
            res = run_slang_sby_task(
                mutated_files=instrumented,
                work_dir=args.output / "native_unit_slang",
                rtl_dir=wide_rtl,
                top=unit,
                tag=f"{unit}_{mode}",
                mode=mode,
                depth=10,
                expect_pass=True,
                include_safety=(mode != "cover"),
                include_cover=(mode == "cover"),
                top_only=True,
                rtl_files_override=[wide_rtl / f"{unit}.sv", *leaves],
            )
            return {
                "task": f"{unit}_{mode}",
                "mode": mode,
                "depth": 10,
                "expect_pass": True,
                "ok": True,
                "seconds": res["seconds"],
                "uncachedSeconds": res["uncachedSeconds"],
                "engine": res["engine"],
                "solver": "bitwuzla",
                "solver_status": res["solver_status"],
                "phases": res["phases"],
                "cache": res["cache"],
            }

        for unit, leaf_glob, modes in [
            ("DitDahA1DataCache", "data*.sv", ["prove"]),
            ("DitDahA1Coherence", None, ["prove", "cover"]),
        ]:
            for mode in modes:
                add_task(f"{unit}_{mode}", partial(run_native_unit, unit, leaf_glob, mode), parents=("native_rtl_build",))
        mut_lsu = args.output / "mut_DitDahA1VectorLsu.sv"
        lsu_txt = (args.rtl_128 / "DitDahA1VectorLsu.sv").read_text()
        m_sw = re.search(r"assign slowMem_request_valid = ([^;]+);", lsu_txt)
        assert m_sw is not None
        mutate_file(
            args.rtl_128 / "DitDahA1VectorLsu.sv",
            mut_lsu,
            m_sw.group(0),
            f"assign slowMem_request_valid = ({m_sw.group(1)}) | (req_valid & req_bits_isStore);",
        )
        add_task("lsu_neg", partial(run_sby, args.output, "lsu_neg", "formal_vector_lsu", "bmc", 6, [mut_lsu, lsu_svs[1]], lsu_wrap, expect_pass=False))

    if 7 in groups:
        print("[7/7] VectorInterruptRetire (vector retirement before interrupt acceptance)", flush=True)
        if irq_rtl is not None:
            for name, fn in prepare_vector_interrupt_retire(irq_rtl, args.output):
                add_task(name, fn)
        else:
            irq_actions: dict[str, Any] = {}

            def build_and_prepare_irq() -> dict[str, Any]:
                build_start = perf_counter()
                built = build_vector_irq_rtl(args.output)
                for task_name, fn in prepare_vector_interrupt_retire(built, args.output):
                    irq_actions[task_name] = fn
                return {"build": "vector_irq_rtl", "seconds": perf_counter() - build_start}

            add_task("vector_irq_rtl_build", build_and_prepare_irq)
            for name in ("vector_irq_prove", "vector_irq_cover", "vector_irq_neg"):
                add_task(name, lambda task_name=name: irq_actions[task_name](), parents=("vector_irq_rtl_build",))

    workers = formal_workers(args.jobs)
    receipts = Path(tempfile.mkdtemp(prefix="run-", dir=args.output)) / "receipts"
    raw_results = schedule(critical_path_estimates(tasks), workers, receipts)
    reports = [item for item in raw_results if isinstance(item, dict) and "task" in item]
    wall_seconds = monotonic() - wall_start

    diel = {
        "vector_int": INT_DIEL_ARCH_COUNT if 1 in groups else 0,
        "vector_perm": PERM_DIEL_ARCH_COUNT if 2 in groups else 0,
        "vector_fp_slide1": FP_SLIDE_DIEL_ARCH_COUNT if 3 in groups else 0,
    }
    diel_count = sum(diel.values())
    timing_summary = {
        "wallSeconds": wall_seconds,
        "totalCpuSeconds": sum(r["seconds"] for r in reports),
        "uncachedCpuSeconds": sum(r.get("uncachedSeconds", r["seconds"]) for r in reports),
        "baseSeconds": sum(r.get("phases", {}).get("base", 0) for r in reports),
        "prepSeconds": sum(r.get("phases", {}).get("prep", 0) for r in reports),
        "modelSeconds": sum(r.get("phases", {}).get("model", 0) for r in reports),
        "solveSeconds": sum(r.get("phases", {}).get("solve", 0) for r in reports),
        "cacheHits": sum(r.get("cache") == "hit" for r in reports),
        "cacheMisses": sum(r.get("cache") != "hit" for r in reports),
        "workers": workers,
        "taskCount": len(reports),
    }
    slowest_tasks = [
        {
            "task": r["task"],
            "mode": r["mode"],
            "engine": r["engine"],
            "solver": r["solver"],
            "seconds": round(r["seconds"], 3),
            "uncachedSeconds": round(r.get("uncachedSeconds", r["seconds"]), 3),
            "phases": r.get("phases", {}),
            "solver_status": r["solver_status"],
            "cache": r.get("cache", "disabled"),
        }
        for r in sorted(reports, key=lambda item: item["seconds"], reverse=True)[:10]
    ]
    summary = {
        "diel_opcodes_proved": {**diel, "total": diel_count},
        "timingSummary": timing_summary,
        "slowestTasks": slowest_tasks,
        "tasks": reports,
    }
    summary_path.write_text(json.dumps(summary, indent=2) + "\n")
    top_summary = ", ".join(
        f"{r['task']}={r['seconds']:.1f}s"
        f"(prep={r['phases']['base']+r['phases']['prep']}s,mod={r['phases']['model']}s,solve={r['phases']['solve']}s,{r['solver']})"
        for r in sorted(reports, key=lambda item: item["seconds"], reverse=True)[:5]
    )
    print(f"Vector formal timing ({len(reports)} tasks, {workers} workers, wall={wall_seconds:.1f}s): {top_summary}", flush=True)
    mutations = sum(not report["expect_pass"] for report in reports)
    diel_status = f", {diel_count}/165 DIEL opcodes" if diel_count else ""
    print(f"ALL_VECTOR_FORMAL_PASS ({len(reports)} tasks, {mutations} negative controls{diel_status})", flush=True)


if __name__ == "__main__":
    main()
