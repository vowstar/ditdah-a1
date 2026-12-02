# SPDX-FileCopyrightText: 2026 Huang Rui <vowstar@gmail.com>
# SPDX-License-Identifier: MIT
"""Coherent 1/2/16-hart SMP RVV 1.0 software verification (WB D$, shared L2, Sv39, 3-issue, console)."""

from __future__ import annotations

import argparse
import json
from pathlib import Path
import re
import subprocess
import sys
from typing import Any

sys.path.insert(0, str(Path(__file__).resolve().parent))
import vector_diff as vd  # noqa: E402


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


def compile_smp_sim(rtl_dir: Path, build_dir: Path, harts: int) -> Path:
    build_dir.mkdir(parents=True, exist_ok=True)
    # Inspect DitDahA1.sv to see whether axi_aw_bits_id is 1-bit or multi-bit and interrupt pins
    top_sv = (rtl_dir / "DitDahA1.sv").read_text()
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
    cpp_path = build_dir / "smp_harness.cpp"
    cpp_path.write_text(cpp_src)
    obj_dir = build_dir / "obj"
    sv_files = [str((rtl_dir / line.strip()).resolve()) for line in (rtl_dir / "filelist.f").read_text().splitlines() if line.strip()]
    vd.run_cmd(
        [
            "verilator", "--cc", "--exe", "--build", "-j", "8", "-Wno-fatal",
            "--output-split", "20000",
            "-CFLAGS", "-O1",
            f"-I{rtl_dir.resolve()}",
            "--top-module", "DitDahA1",
            "--Mdir", str(obj_dir),
            *sv_files,
            str(cpp_path),
        ],
        timeout=900,
    )
    return obj_dir / "VDitDahA1"


def run_smp_config(harts: int, vlen: int, dlen: int, base_config: Path, output: Path, max_cycles: int) -> dict[str, Any]:
    tag = f"harts{harts}_v{vlen}_d{dlen}"
    work = output / tag
    rtl_dir = build_smp_rtl(harts, vlen, dlen, base_config, work / "rtl")
    elf, bin_p, symbols = compile_smp_elf(harts, work / "sw")
    sim_bin = compile_smp_sim(rtl_dir, work / "sim", harts)
    results_addr = symbols["__test_results"]
    res = vd.run_cmd([str(sim_bin), str(bin_p), f"{results_addr:x}", str(max_cycles)], timeout=900)
    out_txt = res.stdout
    assert "SMP_DONE=1 FAIL=0" in out_txt, f"SMP {tag} failed:\n{out_txt}"
    for h in range(harts):
        expected_tag = f"H{h:x}V"
        assert expected_tag in out_txt, f"Missing console output {expected_tag} for hart {h}:\n{out_txt}"
    assert "SMP VECTOR OK" in out_txt, f"Missing SMP VECTOR OK banner:\n{out_txt}"
    m = re.search(r"CYCLES=(\d+)", out_txt)
    cycles = int(m.group(1)) if m else -1
    print(f"[SMP VECTOR PASS] {tag}: {harts}/{harts} harts RESULT=1, WB D$+L2+Sv39+3-issue coherent, cycles={cycles}")
    neg_ok = None
    if harts == 2:
        _, neg_bin, neg_syms = compile_smp_elf(harts, work / "sw_neg", extra_cflags=["-DDITDAH_NEG_CORRUPT_SHARED=1"])
        neg_res = subprocess.run(
            [str(sim_bin), str(neg_bin), f"{neg_syms['__test_results']:x}", str(max_cycles)],
            capture_output=True,
            text=True,
            timeout=900,
        )
        assert neg_res.returncode != 0 and "HART 0 RESULT=5" in neg_res.stdout, (
            f"SMP coherence negative control was NOT rejected as expected:\n{neg_res.stdout}"
        )
        neg_ok = True
        print(f"[SMP VECTOR NEG REJECTED] {tag}: missing hart 1 publish caught by hart 0 (RESULT=5)")
    return {"harts": harts, "vlen": vlen, "dlen": dlen, "cycles": cycles, "console_ok": True, "neg_rejected": neg_ok}


def main() -> None:
    parser = argparse.ArgumentParser()
    parser.add_argument("--output", type=Path, default=Path("result/vector-smp"))
    parser.add_argument("--base-config", type=Path, default=Path("software/platform.json"))
    parser.add_argument("--harts", nargs="+", type=int, default=[1, 2, 16])
    args = parser.parse_args()

    results = []
    for h in args.harts:
        if h == 16:
            # 16 harts x 1 lane (VLEN=128/DLEN=64) = 16 parallel vector lanes + WB D$ + L2 + Sv39 + 3-issue
            results.append(run_smp_config(16, 128, 64, args.base_config, args.output, max_cycles=1500000))
        else:
            results.append(run_smp_config(h, 512, 512, args.base_config, args.output, max_cycles=800000))

    args.output.mkdir(parents=True, exist_ok=True)
    (args.output / "summary.json").write_text(json.dumps(results, indent=2) + "\n")
    print("ALL_VECTOR_SMP_TESTS_PASS")


if __name__ == "__main__":
    main()
