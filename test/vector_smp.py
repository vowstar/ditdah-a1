# SPDX-FileCopyrightText: 2026 Huang Rui <vowstar@gmail.com>
# SPDX-License-Identifier: MIT
"""Coherent 1/2/16-hart SMP RVV 1.0 software verification (WB D$, shared L2, Sv39, 3-issue, console)."""

from __future__ import annotations

import argparse
from concurrent.futures import ThreadPoolExecutor
from contextlib import contextmanager
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile
import threading
from time import monotonic
from typing import Any

sys.path.insert(0, str(Path(__file__).resolve().parent))
from dag_runner import worker_limit  # noqa: E402
from simulator_cache import compile_sim  # noqa: E402
import vector_diff as vd  # noqa: E402


class _SlotBudget:
    """Bounded worker-slot pool preventing oversubscription across compile and sim tasks."""

    def __init__(self, total: int) -> None:
        self._total = max(1, total)
        self._free = self._total
        self._cond = threading.Condition()

    @contextmanager
    def acquire(self, count: int):
        need = max(1, min(count, self._total))
        with self._cond:
            while self._free < need:
                self._cond.wait()
            self._free -= need
        try:
            yield
        finally:
            with self._cond:
                self._free += need
                self._cond.notify_all()


def _resolve_jobs(requested: int | None) -> int:
    if requested is not None:
        if requested < 1:
            raise ValueError("--jobs must be positive")
        return requested
    env_slots = os.environ.get("DITDAH_PARALLEL_SLOTS")
    if env_slots:
        return max(1, int(env_slots))
    return worker_limit(min(6, os.cpu_count() or 1), 2)


RAM_BASE = 0x80000000
RAM_BYTES = 524288  # 512 KiB matching software/platform.json
CONSOLE_BASE = 0x10000000


def compile_smp_elf(
    harts: int,
    work_dir: Path,
    stack_bytes: int = 2048,
    extra_cflags: list[str] | None = None,
) -> tuple[Path, Path, dict[str, int]]:
    work_dir.mkdir(parents=True, exist_ok=True)
    gcc = vd.find_tool("riscv64-unknown-elf-gcc", "RISCV_GCC", "/usr/bin/riscv64-unknown-elf-gcc")
    nm = vd.find_tool("riscv64-unknown-elf-nm", "RISCV_NM", "/usr/bin/riscv64-unknown-elf-nm")
    runtime = Path("software/runtime")
    elf = work_dir / "vector_smp.elf"
    bin_p = work_dir / "vector_smp.bin"
    defs = {
        "__ram_base": RAM_BASE,
        "__ram_bytes": RAM_BYTES,
        "__hart_count": harts,
        "__stack_bytes": stack_bytes,
        "__console_base": CONSOLE_BASE,
        "__local_interrupt_base": 0x02000000,
    }
    cmd = [
        gcc,
        "-march=rv64imafdv_zicsr_zifencei_zvfhmin_zvbb_zvkt",
        "-mabi=lp64d",
        "-mcmodel=medany",
        "-O2",
        "-ffreestanding",
        "-fno-builtin",
        "-fno-stack-protector",
        "-msmall-data-limit=0",
        "-nostdlib",
        "-nostartfiles",
        "-Wl,--no-relax",
        f"-DDITDAH_HART_COUNT={harts}",
        f"-DDITDAH_RAM_BASE={RAM_BASE}",
        f"-DDITDAH_RAM_BYTES={RAM_BYTES}",
        f"-DDITDAH_CONSOLE_BASE={CONSOLE_BASE}",
        *(extra_cflags or []),
        "-T",
        str(runtime / "link.ld"),
        *(f"-Wl,--defsym={k}={v}" for k, v in defs.items()),
        str(runtime / "start.S"),
        str(runtime / "console.S"),
        "software/tests/vector_smp.c",
        "-o",
        str(elf),
    ]
    vd.run_cmd(cmd)
    vd.elf_to_bin(elf, bin_p, ram_base=RAM_BASE, size=RAM_BYTES)
    symbols: dict[str, int] = {}
    out = subprocess.check_output([nm, "-g", "--defined-only", str(elf)], text=True)
    for line in out.splitlines():
        parts = line.split()
        if len(parts) == 3:
            symbols[parts[2]] = int(parts[0], 16)
    return elf, bin_p, symbols


def build_smp_rtl(
    harts: int,
    vlen: int,
    dlen: int,
    base_config: Path,
    rtl_dir: Path,
) -> Path:
    if (rtl_dir / "filelist.f").is_file():
        return rtl_dir
    rtl_dir.mkdir(parents=True, exist_ok=True)
    base = json.loads(base_config.read_text())
    cfg = dict(base.get("parameters", base))
    cfg.update({
        "hartCount": harts,
        "issueWidth": 3,
        "axiDataBits": 64,
        "iCacheBytes": 8192,
        "dCacheBytes": 8192,
        "dCacheWays": 2,
        "dCacheWriteback": True,
        "dCacheRefillBytes": 64,
        "l2CacheBytes": 131072,
        "fabricReadSlots": 4 if harts > 1 else 2,
        "enableBurstRefill": True,
        "pmpEntries": 16,
        "enableM": True,
        "enableA": True,
        "enableC": False,
        "enableZba": False,
        "enableZbb": False,
        "enableZbs": False,
        "enableZicond": False,
        "enableZimop": False,
        "enableZcb": False,
        "enableZcmop": False,
        "enableZfa": False,
        "enableZfhmin": True,
        "floatingPointBits": 64,
        "enableUserMode": True,
        "enableSupervisorMode": True,
        "enableHypervisorMode": False,
        "enableInterrupts": True,
        "enableCounters": False,
        "virtualAddressBits": 39,
        "tlbEntries": 4,
        "iTlbEntries": 4,
        "dTlbEntries": 4,
        "asidBits": 4,
        "enableVector": True,
        "vectorVlen": vlen,
        "vectorDlen": dlen,
        "vectorQueueEntries": 8,
        "vectorMemBits": min(dlen, 256),
        "enableZvfhmin": True,
        "enableZvbb": True,
        "enableTrace": False,
    })
    cfg_path = rtl_dir / "input.json"
    cfg_path.write_text(json.dumps(cfg, indent=2) + "\n")
    vd.run_cmd(
        ["build-ditdah-a1", "--no-trace", "--config", str(cfg_path), "--output", str(rtl_dir)],
        timeout=600,
    )
    return rtl_dir


def compile_smp_sim(
    rtl_dir: Path,
    build_dir: Path,
    harts: int,
    dlen: int = 64,
    build_jobs: int = 4,
    sim_threads: int = 1,
) -> Path:
    build_dir.mkdir(parents=True, exist_ok=True)
    irq_ties = "\n".join(
        f"    dut->interrupts_{h}_software = 0; dut->interrupts_{h}_timer = 0; dut->interrupts_{h}_external = 0;"
        for h in range(harts)
    )
    cpp_src = f"""// SPDX-FileCopyrightText: 2026 Huang Rui <vowstar@gmail.com>
// SPDX-License-Identifier: MIT
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <deque>
#include <fstream>
#include <iostream>
#include <string>
#include <vector>
#include "VDitDahA1.h"
#include "verilated.h"

static constexpr uint64_t RAM_BASE = 0x{RAM_BASE:x}ULL;
static constexpr uint64_t RAM_BYTES = 0x{RAM_BYTES:x}ULL;
static constexpr uint64_t CONSOLE_BASE = 0x{CONSOLE_BASE:x}ULL;
static constexpr int HARTS = {harts};

struct ReadBeat {{ uint64_t data; uint32_t id; uint8_t resp; bool last; }};
struct WriteResp {{ uint32_t id; uint8_t resp; }};
struct ExclRes {{ bool valid; uint64_t addr; uint32_t bytes; }};

int main(int argc, char **argv) {{
  Verilated::commandArgs(argc, argv);
  if (argc < 4) {{
    std::fprintf(stderr, "Usage: %s <bin> <results_addr_hex> <max_cycles>\\n", argv[0]);
    return 2;
  }}
  std::string bin_path = argv[1];
  uint64_t results_addr = std::strtoull(argv[2], nullptr, 16);
  uint64_t max_cycles = std::strtoull(argv[3], nullptr, 10);

  std::vector<uint8_t> ram(RAM_BYTES, 0);
  {{
    std::ifstream ifs(bin_path, std::ios::binary);
    if (!ifs) {{ std::fprintf(stderr, "Failed to open %s\\n", bin_path.c_str()); return 2; }}
    ifs.read(reinterpret_cast<char *>(ram.data()), RAM_BYTES);
  }}

  auto *dut = new VDitDahA1();
  auto set_irqs = [&]() {{
    dut->timeTick = 0;
{irq_ties}
  }};

  dut->clock = 0;
  dut->reset = 1;
  set_irqs();
  dut->axi_aw_ready = 1;
  dut->axi_w_ready = 1;
  dut->axi_b_valid = 0;
  dut->axi_b_bits_resp = 0;
  dut->axi_b_bits_id = 0;
  dut->axi_ar_ready = 1;
  dut->axi_r_valid = 0;
  dut->axi_r_bits_data = 0;
  dut->axi_r_bits_resp = 0;
  dut->axi_r_bits_id = 0;
  dut->axi_r_bits_last = 0;

  for (int i = 0; i < 8; ++i) {{
    dut->clock = 0; dut->eval();
    dut->clock = 1; dut->eval();
  }}
  dut->reset = 0;

  // AXI4 state (INCR bursts up to 256 beats + AXI4 exclusive monitor for LR/SC/AMO)
  bool aw_active = false;
  uint64_t aw_addr = 0;
  uint32_t aw_size = 0;
  uint32_t aw_id = 0;
  bool aw_lock = false;
  bool aw_excl_ok = false;
  std::vector<ExclRes> excl(HARTS, ExclRes{{false, 0, 0}});
  std::deque<WriteResp> b_queue;
  std::deque<ReadBeat> r_queue;
  std::vector<std::string> console(HARTS);

  auto clear_excl_overlap = [&](uint64_t addr, uint32_t bytes) {{
    for (auto &r : excl) {{
      if (r.valid && !(addr + bytes <= r.addr || r.addr + r.bytes <= addr)) {{
        r.valid = false;
      }}
    }}
  }};

  auto read_u64 = [&](uint64_t addr) -> uint64_t {{
    uint64_t aligned = addr & ~7ULL;
    if (aligned >= RAM_BASE && aligned + 8 <= RAM_BASE + RAM_BYTES) {{
      uint64_t v = 0;
      std::memcpy(&v, &ram[aligned - RAM_BASE], 8);
      return v;
    }}
    return 0;
  }};

  auto write_beat = [&](uint64_t addr, uint64_t data, uint8_t strb) {{
    uint64_t aligned = addr & ~7ULL;
    if (aligned >= RAM_BASE && aligned + 8 <= RAM_BASE + RAM_BYTES) {{
      uint64_t off = aligned - RAM_BASE;
      for (int b = 0; b < 8; ++b) {{
        if ((strb >> b) & 1) ram[off + b] = static_cast<uint8_t>((data >> (b * 8)) & 0xFF);
      }}
      clear_excl_overlap(aligned, 8);
      return;
    }}
    if (addr >= CONSOLE_BASE && addr < CONSOLE_BASE + 4ULL * HARTS) {{
      int h = static_cast<int>((addr - CONSOLE_BASE) / 4);
      int shift = static_cast<int>((addr & 7ULL) * 8);
      char ch = static_cast<char>((data >> shift) & 0x7F);
      console[h].push_back(ch);
    }}
  }};

  bool all_done = false;
  bool any_fail = false;
  uint64_t cyc = 0;
  for (; cyc < max_cycles; ++cyc) {{
    // Drive combinational ready/valid before posedge
    dut->axi_aw_ready = !aw_active;
    dut->axi_w_ready = aw_active;
    dut->axi_b_valid = !b_queue.empty();
    dut->axi_b_bits_resp = b_queue.empty() ? 0 : b_queue.front().resp;
    dut->axi_b_bits_id = b_queue.empty() ? 0 : b_queue.front().id;
    dut->axi_ar_ready = r_queue.size() < 64;
    dut->axi_r_valid = !r_queue.empty();
    if (!r_queue.empty()) {{
      dut->axi_r_bits_data = r_queue.front().data;
      dut->axi_r_bits_resp = r_queue.front().resp;
      dut->axi_r_bits_id = r_queue.front().id;
      dut->axi_r_bits_last = r_queue.front().last ? 1 : 0;
    }} else {{
      dut->axi_r_bits_data = 0;
      dut->axi_r_bits_resp = 0;
      dut->axi_r_bits_id = 0;
      dut->axi_r_bits_last = 0;
    }}

    dut->clock = 0;
    dut->eval();

    // Capture handshakes at rising edge
    bool aw_fire = dut->axi_aw_valid && dut->axi_aw_ready;
    uint64_t cur_aw_addr = dut->axi_aw_bits_addr;
    uint32_t cur_aw_size = dut->axi_aw_bits_size;
    uint32_t cur_aw_id = dut->axi_aw_bits_id;
    bool cur_aw_lock = dut->axi_aw_bits_lock != 0;
    bool w_fire = dut->axi_w_valid && dut->axi_w_ready;
    uint64_t cur_w_data = dut->axi_w_bits_data;
    uint8_t cur_w_strb = dut->axi_w_bits_strb;
    bool cur_w_last = dut->axi_w_bits_last != 0;
    bool b_fire = dut->axi_b_valid && dut->axi_b_ready;
    bool ar_fire = dut->axi_ar_valid && dut->axi_ar_ready;
    uint64_t cur_ar_addr = dut->axi_ar_bits_addr;
    uint32_t cur_ar_len = dut->axi_ar_bits_len;
    uint32_t cur_ar_size = dut->axi_ar_bits_size;
    uint32_t cur_ar_id = dut->axi_ar_bits_id;
    bool cur_ar_lock = dut->axi_ar_bits_lock != 0;
    bool r_fire = dut->axi_r_valid && dut->axi_r_ready;

    dut->clock = 1;
    dut->eval();

    if (b_fire) b_queue.pop_front();
    if (r_fire) r_queue.pop_front();

    if (aw_fire) {{
      aw_active = true;
      aw_addr = cur_aw_addr;
      aw_size = 1u << cur_aw_size;
      aw_id = cur_aw_id;
      aw_lock = cur_aw_lock;
      if (aw_lock) {{
        uint32_t slot = aw_id % HARTS;
        aw_excl_ok = excl[slot].valid && excl[slot].addr == aw_addr && excl[slot].bytes == aw_size;
      }} else {{
        aw_excl_ok = true;
      }}
    }}
    if (w_fire) {{
      if (!aw_lock || aw_excl_ok) {{
        write_beat(aw_addr, cur_w_data, cur_w_strb);
      }}
      aw_addr += aw_size;
      if (cur_w_last) {{
        aw_active = false;
        uint8_t bresp = (aw_lock && aw_excl_ok) ? 1 : 0;
        if (aw_lock) excl[aw_id % HARTS].valid = false;
        b_queue.push_back(WriteResp{{aw_id, bresp}});
      }}
    }}
    if (ar_fire) {{
      uint32_t step = 1u << cur_ar_size;
      uint64_t addr = cur_ar_addr;
      uint8_t rresp = 0;
      if (cur_ar_lock && cur_ar_len == 0 && addr >= RAM_BASE && addr + step <= RAM_BASE + RAM_BYTES) {{
        excl[cur_ar_id % HARTS] = ExclRes{{true, addr, step}};
        rresp = 1;
      }}
      for (uint32_t b = 0; b <= cur_ar_len; ++b) {{
        r_queue.push_back(ReadBeat{{read_u64(addr), cur_ar_id, rresp, b == cur_ar_len}});
        addr += step;
      }}
    }}

    if ((cyc & 255) == 255) {{
      int finished = 0;
      for (int h = 0; h < HARTS; ++h) {{
        uint64_t res = read_u64(results_addr + 8ULL * h);
        if (res != 0) {{
          finished++;
          if (res != 1) any_fail = true;
        }}
      }}
      if (finished == HARTS) {{
        all_done = true;
        break;
      }}
    }}
  }}

  for (int h = 0; h < HARTS; ++h) {{
    uint64_t res = read_u64(results_addr + 8ULL * h);
    std::printf("HART %d RESULT=%llu CONSOLE=%s", h, static_cast<unsigned long long>(res), console[h].c_str());
    if (console[h].empty() || console[h].back() != '\\n') std::printf("\\n");
  }}
  std::printf("SMP_DONE=%d FAIL=%d CYCLES=%llu\\n", all_done ? 1 : 0, any_fail ? 1 : 0, static_cast<unsigned long long>(cyc));
  delete dut;
  return (all_done && !any_fail) ? 0 : 1;
}}
"""
    sv_files = [
        (rtl_dir / line.strip()).resolve()
        for line in (rtl_dir / "filelist.f").read_text().splitlines()
        if line.strip() and not line.strip().startswith("ref_")
    ]
    hier_blocks: list[str] = []
    if harts > 1:
        hier_blocks.append("DitDahA1Core")
    if dlen > 64:
        hier_blocks.extend(["DitDahA1VectorInt", "DitDahA1VectorFp"])
    with tempfile.TemporaryDirectory() as temp:
        bench = Path(temp)
        cpp_path = bench / "smp_harness.cpp"
        cpp_path.write_text(cpp_src)
        extra_flags: list[str] = []
        extra_files: list[Path] = []
        if hier_blocks:
            vlt_path = bench / "hier_blocks.sv"
            vlt_path.write_text(
                "`verilator_config\n"
                + "".join(f'hier_block -module "{mod}"\n' for mod in hier_blocks)
            )
            extra_flags.append("--hierarchical")
            extra_files.append(vlt_path)
        if sim_threads > 1:
            extra_flags.extend(["--threads", str(sim_threads)])
        command = [
            "verilator", "--cc", "--exe", "--build", "-j", str(build_jobs), "-Wno-fatal",
            *extra_flags,
            "--output-split", "20000",
            "-MAKEFLAGS", "OPT_FAST=-O1 OPT_SLOW=-O0 OPT_GLOBAL=-O1",
            f"-I{rtl_dir.resolve()}",
            "--top-module", "DitDahA1",
            "--Mdir", build_dir / "obj",
            *extra_files,
            *sv_files,
            cpp_path,
        ]
        binary = compile_sim(command, rtl_dir, bench, build_dir)
    (build_dir / "smp_harness.cpp").write_text(cpp_src)
    return binary


def run_smp_config(
    harts: int,
    vlen: int,
    dlen: int,
    base_config: Path,
    output: Path,
    max_cycles: int,
    budget: _SlotBudget | None = None,
    build_jobs: int = 4,
    sim_threads: int = 1,
    sim_pool: ThreadPoolExecutor | None = None,
) -> dict[str, Any]:
    t_start = monotonic()
    tag = f"harts{harts}_v{vlen}_d{dlen}"
    work = output / tag
    timing: dict[str, float] = {}

    def _with_slots(n: int):
        return budget.acquire(n) if budget is not None else _SlotBudget(n).acquire(n)

    with _with_slots(1):
        t0 = monotonic()
        rtl_dir = build_smp_rtl(harts, vlen, dlen, base_config, work / "rtl")
        timing["rtl_gen"] = round(monotonic() - t0, 3)

    t0 = monotonic()
    _, bin_p, symbols = compile_smp_elf(harts, work / "sw")
    neg_bin = None
    neg_syms: dict[str, int] = {}
    if harts == 2:
        _, neg_bin, neg_syms = compile_smp_elf(
            harts, work / "sw_neg", extra_cflags=["-DDITDAH_NEG_CORRUPT_SHARED=1"],
        )
    timing["sw_compile"] = round(monotonic() - t0, 3)

    with _with_slots(build_jobs):
        t0 = monotonic()
        sim_bin = compile_smp_sim(
            rtl_dir, work / "sim", harts, dlen=dlen, build_jobs=build_jobs, sim_threads=sim_threads,
        )
        timing["compile"] = round(monotonic() - t0, 3)

    return _execute_smp_sim(
        harts, vlen, dlen, tag, sim_bin, bin_p, symbols, neg_bin, neg_syms,
        max_cycles, timing, t_start, budget, sim_threads, sim_pool,
    )


def _execute_smp_sim(
    harts: int,
    vlen: int,
    dlen: int,
    tag: str,
    sim_bin: Path,
    bin_p: Path,
    symbols: dict[str, int],
    neg_bin: Path | None,
    neg_syms: dict[str, int],
    max_cycles: int,
    timing: dict[str, float],
    t_start: float,
    budget: _SlotBudget | None,
    sim_threads: int,
    sim_pool: ThreadPoolExecutor | None,
) -> dict[str, Any]:
    def _with_slots(n: int):
        return budget.acquire(n) if budget is not None else _SlotBudget(n).acquire(n)

    results_addr = symbols["__test_results"]

    def _run_pos() -> tuple[str, float]:
        with _with_slots(sim_threads):
            ts = monotonic()
            res = vd.run_cmd([str(sim_bin), str(bin_p), f"{results_addr:x}", str(max_cycles)], timeout=900)
            return res.stdout, round(monotonic() - ts, 3)

    def _run_neg() -> tuple[subprocess.CompletedProcess[str], float]:
        with _with_slots(sim_threads):
            ts = monotonic()
            res = subprocess.run(
                [str(sim_bin), str(neg_bin), f"{neg_syms['__test_results']:x}", str(max_cycles)],
                capture_output=True,
                text=True,
                timeout=900,
            )
            return res, round(monotonic() - ts, 3)

    if harts == 2 and sim_pool is not None:
        neg_fut = sim_pool.submit(_run_neg)
        out_txt, timing["sim"] = _run_pos()
        neg_res, timing["neg_sim"] = neg_fut.result()
    else:
        out_txt, timing["sim"] = _run_pos()
        neg_res = None
        if harts == 2:
            neg_res, timing["neg_sim"] = _run_neg()

    assert "SMP_DONE=1 FAIL=0" in out_txt, f"SMP {tag} failed:\n{out_txt}"
    for h in range(harts):
        expected_tag = f"H{h:x}V"
        assert expected_tag in out_txt, f"Missing console output {expected_tag} for hart {h}:\n{out_txt}"
    assert "SMP VECTOR OK" in out_txt, f"Missing SMP VECTOR OK banner:\n{out_txt}"
    m = re.search(r"CYCLES=(\d+)", out_txt)
    cycles = int(m.group(1)) if m else -1
    print(
        f"[SMP VECTOR PASS] {tag}: {harts}/{harts} harts RESULT=1, WB D$+L2+Sv39+3-issue coherent, "
        f"cycles={cycles} ({timing['sim']:.2f}s sim)"
    )
    neg_ok = None
    if harts == 2:
        assert neg_res is not None
        assert neg_res.returncode != 0 and "HART 0 RESULT=5" in neg_res.stdout, (
            f"SMP coherence negative control was NOT rejected as expected:\n{neg_res.stdout}"
        )
        neg_ok = True
        print(
            f"[SMP VECTOR NEG REJECTED] {tag}: missing hart 1 publish caught by hart 0 "
            f"(RESULT=5, {timing['neg_sim']:.2f}s)"
        )
    return {
        "harts": harts,
        "vlen": vlen,
        "dlen": dlen,
        "cycles": cycles,
        "console_ok": True,
        "neg_rejected": neg_ok,
        "seconds": round(monotonic() - t_start, 3),
        "timing": timing,
    }


def main() -> None:
    parser = argparse.ArgumentParser()
    parser.add_argument("--output", type=Path, default=Path("result/vector-smp"))
    parser.add_argument("--base-config", type=Path, default=Path("software/platform.json"))
    parser.add_argument("--harts", nargs="+", type=int, default=[1, 2, 16])
    parser.add_argument("--jobs", type=int, default=None)
    args = parser.parse_args()

    jobs = _resolve_jobs(args.jobs)
    build_jobs = min(4, jobs)
    budget = _SlotBudget(jobs)

    specs: list[tuple[int, int, int, int, int]] = []
    for h in args.harts:
        if h == 16:
            # 16 harts x 1 lane (VLEN=128/DLEN=64) = 16 parallel vector lanes + WB D$ + L2 + Sv39 + 3-issue
            specs.append((16, 128, 64, 1500000, min(4, jobs)))
        else:
            specs.append((h, 512, 512, 800000, 1))

    # Build RTL and software for all hart counts in parallel.
    def _prep(idx: int) -> dict[str, Any]:
        t_start = monotonic()
        h, vlen, dlen, max_cyc, sim_thr = specs[idx]
        tag = f"harts{h}_v{vlen}_d{dlen}"
        work = args.output / tag
        timing: dict[str, float] = {}
        t0 = monotonic()
        rtl_dir = build_smp_rtl(h, vlen, dlen, args.base_config, work / "rtl")
        timing["rtl_gen"] = round(monotonic() - t0, 3)
        t0 = monotonic()
        _, bin_p, symbols = compile_smp_elf(h, work / "sw")
        neg_bin = None
        neg_syms: dict[str, int] = {}
        if h == 2:
            _, neg_bin, neg_syms = compile_smp_elf(
                h, work / "sw_neg", extra_cflags=["-DDITDAH_NEG_CORRUPT_SHARED=1"],
            )
        timing["sw_compile"] = round(monotonic() - t0, 3)
        return {
            "idx": idx, "harts": h, "vlen": vlen, "dlen": dlen, "max_cyc": max_cyc,
            "sim_thr": sim_thr, "tag": tag, "work": work, "rtl_dir": rtl_dir,
            "bin_p": bin_p, "symbols": symbols, "neg_bin": neg_bin, "neg_syms": neg_syms,
            "timing": timing, "t_start": t_start,
        }

    with ThreadPoolExecutor(max_workers=max(1, min(jobs, len(specs)))) as prep_pool:
        prepped = {p["idx"]: p for p in prep_pool.map(_prep, range(len(specs)))}

    # Compile harts=2 first so its 1-slot pos+neg sims overlap with harts=16 and harts=1 compiles.
    compile_order = sorted(range(len(specs)), key=lambda i: (specs[i][0] != 2, -specs[i][0]))
    results_by_idx: dict[int, dict[str, Any]] = {}
    deferred_heavy: list[dict[str, Any]] = []
    with ThreadPoolExecutor(max_workers=max(1, jobs)) as sim_pool:
        sim_futs: dict[Any, int] = {}
        for idx in compile_order:
            p = prepped[idx]
            with budget.acquire(build_jobs):
                t0 = monotonic()
                p["sim_bin"] = compile_smp_sim(
                    p["rtl_dir"], p["work"] / "sim", p["harts"],
                    dlen=p["dlen"], build_jobs=build_jobs, sim_threads=p["sim_thr"],
                )
                p["timing"]["compile"] = round(monotonic() - t0, 3)
            if p["sim_thr"] == 1:
                sim_futs[sim_pool.submit(
                    _execute_smp_sim,
                    p["harts"], p["vlen"], p["dlen"], p["tag"], p["sim_bin"],
                    p["bin_p"], p["symbols"], p["neg_bin"], p["neg_syms"],
                    p["max_cyc"], p["timing"], p["t_start"], budget, p["sim_thr"],
                    sim_pool if jobs > 1 else None,
                )] = idx
            else:
                deferred_heavy.append(p)
        for p in deferred_heavy:
            sim_futs[sim_pool.submit(
                _execute_smp_sim,
                p["harts"], p["vlen"], p["dlen"], p["tag"], p["sim_bin"],
                p["bin_p"], p["symbols"], p["neg_bin"], p["neg_syms"],
                p["max_cyc"], p["timing"], p["t_start"], budget, p["sim_thr"],
                sim_pool if jobs > 1 else None,
            )] = p["idx"]
        for fut, idx in sim_futs.items():
            results_by_idx[idx] = fut.result()

    results = [results_by_idx[i] for i in range(len(specs))]
    args.output.mkdir(parents=True, exist_ok=True)
    (args.output / "summary.json").write_text(json.dumps(results, indent=2) + "\n")
    print("ALL_VECTOR_SMP_TESTS_PASS")


if __name__ == "__main__":
    main()
