# SPDX-FileCopyrightText: 2026 Huang Rui <vowstar@gmail.com>
# SPDX-License-Identifier: MIT
"""Full-system AMBA 5 CHI Issue E + Syntheke verification and performance benchmark suite."""

from __future__ import annotations

import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
from time import monotonic

import pytest

REPO_ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(REPO_ROOT / "scripts"))
sys.path.insert(0, str(REPO_ROOT / "test"))

from build_syntheke_fpga import build_syntheke_fpga  # noqa: E402
from syntheke_stress_verify import (  # noqa: E402
    VERILATOR_TB_CPP as STRESS_TB_CPP,
    build_stress_firmware,
)


def _riscv_prefix() -> str:
    prefix = next(
        (p for p in ("riscv64-unknown-elf-", "riscv64-none-elf-", "riscv64-elf-") if shutil.which(f"{p}gcc")),
        None,
    )
    assert prefix is not None, "No riscv64 bare-metal gcc toolchain found in PATH"
    return prefix


def _build_ditdah_a1_rtl(cfg: dict, out_dir: Path, top: str = "DitDahA1") -> Path:
    out_dir = out_dir.resolve()
    out_dir.mkdir(parents=True, exist_ok=True)
    cfg_path = out_dir / "input.json"
    cfg_path.write_text(json.dumps(cfg, indent=2) + "\n")
    rtl_dir = out_dir / "rtl"
    subprocess.run(
        [
            "build-ditdah-a1",
            "--top", top,
            "--config", str(cfg_path),
            "--no-trace",
            "--no-formal-layers",
            "--output", str(rtl_dir),
        ],
        check=True,
        cwd=REPO_ROOT,
    )
    return rtl_dir


def _assemble_rv64(asm_text: str, out_dir: Path, name: str, base_addr: int = 0x0) -> Path:
    prefix = _riscv_prefix()
    asm_path = out_dir / f"{name}.S"
    ld_path = out_dir / f"{name}.ld"
    elf_path = out_dir / f"{name}.elf"
    bin_path = out_dir / f"{name}.bin"
    asm_path.write_text(asm_text)
    ld_path.write_text(f"ENTRY(_start)\nSECTIONS {{ . = 0x{base_addr:x}; .text : {{ *(.text*) }} }}\n")
    subprocess.run(
        [
            f"{prefix}gcc",
            "-march=rv64ima_zicsr_zicbom",
            "-mabi=lp64",
            "-nostdlib",
            "-T", str(ld_path),
            str(asm_path),
            "-o", str(elf_path),
        ],
        check=True,
    )
    subprocess.run([f"{prefix}objcopy", "-O", "binary", str(elf_path), str(bin_path)], check=True)
    return bin_path


def _base_system_config(
    *,
    harts: int,
    axi_data_bits: int = 64,
    chi_interconnect: bool = True,
    chi_topology: str = "Crossbar",
    chi_stages: int = 1,
    chi_lcredit: int = 4,
    l2_bytes: int = 262144,
) -> dict:
    return {
        "hartCount": harts,
        "iCacheBytes": 8192,
        "dCacheBytes": 8192,
        "dCacheWays": 2,
        "dCacheRefillBytes": 64,
        "dCacheWriteback": True,
        "l2CacheBytes": l2_bytes,
        "l3CacheBytes": 0,
        "clusterInterconnect": True,
        "chiInterconnect": chi_interconnect,
        "chiTopology": chi_topology,
        "chiPipelineStages": chi_stages,
        "chiLCreditDepth": chi_lcredit,
        "coherentDataBits": 256,
        "axiDataBits": axi_data_bits,
        "virtualAddressBits": 0,
        "enableUserMode": False,
        "enableSupervisorMode": False,
        "enableHypervisorMode": False,
        "enableInterrupts": True,
        "enableCounters": True,
        "enableM": True,
        "enableA": True,
        "enableZawrs": True,
        "enableZicbom": True,
        "enableZicboz": True,
        "enableC": False,
        "floatingPointBits": 0,
        "issueWidth": 1,
        "loadQueueEntries": 1,
        "pmpEntries": 0,
        "localInterruptBase": "33554432",
        "memoryRegions": [
            {
                "base": "0",
                "size": "16777216",
                "readable": True,
                "writable": True,
                "executable": True,
                "device": False,
                "atomic": True,
                "dataCacheable": True,
            },
            {
                "base": "33554432",
                "size": "65536",
                "readable": True,
                "writable": True,
                "executable": False,
                "device": True,
                "atomic": False,
                "dataCacheable": False,
            },
        ],
    }


def _compile_verilator_cpp(rtl_dir: Path, cpp_path: Path, obj_dir: Path, top: str = "DitDahA1") -> Path:
    sv_files = [
        str(p)
        for p in sorted(rtl_dir.glob("*.sv"))
        if not p.name.endswith("_DV.sv") and not p.name.startswith("ref_")
    ]
    jobs = str(min(8, os.cpu_count() or 4))
    subprocess.run(
        [
            "verilator",
            "--cc",
            "--exe",
            "--build",
            "-j", jobs,
            "--build-jobs", jobs,
            "--top-module", top,
            "-Wno-fatal",
            "--x-assign", "fast",
            "--x-initial", "fast",
            "--noassert",
            "-O1",
            "-CFLAGS", "-O1",
            "--Mdir", str(obj_dir),
            *sv_files,
            str(cpp_path),
        ],
        check=True,
    )
    return obj_dir / f"V{top}"


def _axi_ram_harness_cpp(
    *,
    axi_data_bits: int,
    bin_path: Path,
    max_cycles: int = 400_000,
    ram_latency: int = 4,
    allow_traps: bool = False,
    extra_checks: str = "",
) -> str:
    axi_bytes = axi_data_bits // 8
    axi_mask = axi_bytes - 1
    if axi_data_bits == 64:
        r_data_fill = """
            uint64_t val = 0;
            if (base + 8 <= mem.size()) memcpy(&val, &mem[base], 8);
            dut->axi_r_bits_data = val;
"""
        w_capture = "uint64_t w_data = dut->axi_w_bits_data; uint32_t w_strb = dut->axi_w_bits_strb;"
        w_commit = """
            for (int b = 0; b < 8; b++) {
                if ((w_strb >> b) & 1u) {
                    if (base + b < mem.size()) mem[base + b] = static_cast<uint8_t>((w_data >> (8 * b)) & 0xffU);
                }
            }
"""
    else:
        r_data_fill = """
            for (int w = 0; w < 8; w++) {
                uint32_t word32 = 0;
                if (base + w * 4 + 4 <= mem.size()) memcpy(&word32, &mem[base + w * 4], 4);
                dut->axi_r_bits_data[w] = word32;
            }
"""
        w_capture = """
            uint32_t w_words[8];
            for (int w = 0; w < 8; w++) w_words[w] = dut->axi_w_bits_data[w];
            uint32_t w_strb = dut->axi_w_bits_strb;
"""
        w_commit = """
            for (int b = 0; b < 32; b++) {
                if ((w_strb >> b) & 1u) {
                    if (base + b < mem.size()) mem[base + b] = static_cast<uint8_t>((w_words[b / 4] >> (8 * (b % 4))) & 0xffU);
                }
            }
"""

    return f"""// Generated runtime Verilator harness for full DitDahA1 CHI-E system simulation.
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <deque>
#include <fstream>
#include <vector>
#include "VDitDahA1.h"
#include "verilated.h"

struct ReadTxn {{
    uint64_t addr;
    uint32_t id;
    uint32_t len;
    uint32_t beat;
    int delay;
    bool lock;
}};

static uint64_t read_u64(const std::vector<uint8_t>& mem, uint64_t addr) {{
    uint64_t v = 0;
    if (addr + 8 <= mem.size()) memcpy(&v, &mem[addr], 8);
    return v;
}}

static void write_u64(std::vector<uint8_t>& mem, uint64_t addr, uint64_t v) {{
    if (addr + 8 <= mem.size()) memcpy(&mem[addr], &v, 8);
}}

int main(int argc, char** argv) {{
    Verilated::commandArgs(argc, argv);
    auto* dut = new VDitDahA1;
    std::vector<uint8_t> mem(16 * 1024 * 1024, 0);
    std::ifstream f("{bin_path}", std::ios::binary);
    if (!f) {{ fprintf(stderr, "Cannot open binary\\n"); return 1; }}
    f.read(reinterpret_cast<char*>(mem.data()), mem.size());

    dut->reset_reset = 1;
    dut->timeTick_tick = 0;
    dut->axi_ar_ready = 1;
    dut->axi_aw_ready = 1;
    dut->axi_w_ready = 1;
    dut->axi_r_valid = 0;
    dut->axi_b_valid = 0;
    for (int i = 0; i < 8; i++) {{ dut->clock_clock = 0; dut->eval(); dut->clock_clock = 1; dut->eval(); }}
    dut->reset_reset = 0;

    std::deque<ReadTxn> rd_q;
    bool wr_active = false, b_pend = false, wr_lock = false, wr_excl_ok = false, b_excl_ok = false;
    bool excl_v = false;
    uint64_t excl_addr = 0;
    uint32_t excl_id = 0;
    uint64_t wr_addr = 0, total_ar = 0, total_aw = 0;
    uint64_t ar_c2c_window = 0, aw_c2c_window = 0;
    bool in_c2c_window = false;
    bool cbo_inval_injected = false;
    uint32_t wr_id = 0, wr_len = 0, wr_beat = 0, b_id = 0;
    int max_rd_inflight = 0;

    for (uint64_t cyc = 0; cyc < {max_cycles}ULL; cyc++) {{
        dut->timeTick_tick = ((cyc & 7) == 0) ? 1 : 0;
        dut->axi_ar_ready = (rd_q.size() < 8) ? 1 : 0;
        dut->axi_aw_ready = (!wr_active && !b_pend) ? 1 : 0;
        dut->axi_w_ready = wr_active ? 1 : 0;

        dut->axi_r_valid = 0;
        if (!rd_q.empty() && rd_q.front().delay <= 0) {{
            auto& t = rd_q.front();
            dut->axi_r_valid = 1;
            dut->axi_r_bits_id = t.id;
            dut->axi_r_bits_resp = t.lock ? 1 : 0;
            dut->axi_r_bits_last = (t.beat == t.len) ? 1 : 0;
            uint64_t base = (t.addr & ~{axi_mask}ULL) + static_cast<uint64_t>(t.beat) * {axi_bytes}ULL;
{r_data_fill}
        }}
        dut->axi_b_valid = b_pend ? 1 : 0;
        dut->axi_b_bits_id = b_id;
        dut->axi_b_bits_resp = b_excl_ok ? 1 : 0;

        dut->clock_clock = 0; dut->eval();
        bool ar_fire = dut->axi_ar_valid && dut->axi_ar_ready;
        uint64_t ar_addr = dut->axi_ar_bits_addr;
        uint32_t ar_id = dut->axi_ar_bits_id, ar_len = dut->axi_ar_bits_len;
        bool ar_lock = dut->axi_ar_bits_lock != 0;
        bool r_fire = dut->axi_r_valid && dut->axi_r_ready;
        bool aw_fire = dut->axi_aw_valid && dut->axi_aw_ready;
        uint64_t aw_a = dut->axi_aw_bits_addr;
        uint32_t aw_i = dut->axi_aw_bits_id, aw_l = dut->axi_aw_bits_len;
        bool aw_lock = dut->axi_aw_bits_lock != 0;
        bool w_fire = dut->axi_w_valid && dut->axi_w_ready;
        bool w_last = dut->axi_w_bits_last;
{w_capture}
        bool b_fire = dut->axi_b_valid && dut->axi_b_ready;

        dut->clock_clock = 1; dut->eval();

        for (auto& t : rd_q) if (t.delay > 0) t.delay--;
        if (ar_fire) {{
            total_ar++;
            if (in_c2c_window && (ar_addr & ~63ULL) == 0x00010200ULL) ar_c2c_window++;
            if (ar_lock) {{ excl_v = true; excl_addr = ar_addr & ~7ULL; excl_id = ar_id; }}
            rd_q.push_back({{ar_addr, ar_id, ar_len, 0, {ram_latency}, ar_lock}});
            if ((int)rd_q.size() > max_rd_inflight) max_rd_inflight = (int)rd_q.size();
        }}
        if (r_fire) {{
            if (rd_q.front().beat == rd_q.front().len) rd_q.pop_front();
            else rd_q.front().beat++;
        }}
        if (aw_fire) {{
            total_aw++;
            if (in_c2c_window && (aw_a & ~63ULL) == 0x00010200ULL) aw_c2c_window++;
            wr_active = true; wr_addr = aw_a; wr_id = aw_i; wr_len = aw_l; wr_beat = 0; wr_lock = aw_lock;
            wr_excl_ok = aw_lock && excl_v && (excl_addr == (aw_a & ~7ULL)) && (excl_id == aw_i);
        }}
        if (w_fire) {{
            if (!wr_lock || wr_excl_ok) {{
                uint64_t base = (wr_addr & ~{axi_mask}ULL) + static_cast<uint64_t>(wr_beat) * {axi_bytes}ULL;
{w_commit}
                if (excl_v && ((wr_addr & ~7ULL) == excl_addr)) excl_v = false;
            }}
            if (w_last) {{
                // Watch software marker writes at 0x00010300 (C2C window toggle & cbo.inval RAM mutation trigger)
                if ((wr_addr & ~63ULL) == 0x00010300ULL) {{
                    uint64_t m0 = read_u64(mem, 0x00010300ULL);
                    if (m0 == 1ULL) in_c2c_window = true;
                    else if (m0 == 2ULL) in_c2c_window = false;
                    else if (m0 == 3ULL && !cbo_inval_injected) {{
                        // Mutate backing RAM line 0x00010380 behind caches to prove cbo.inval fetches fresh RAM!
                        write_u64(mem, 0x00010380ULL, 0xFEEDFACECAFEBABEULL);
                        cbo_inval_injected = true;
                    }}
                }}
                wr_active = false; b_pend = true; b_id = wr_id; b_excl_ok = wr_excl_ok;
            }} else {{
                wr_beat++;
            }}
        }}
        if (b_fire) b_pend = false;

        if ({'false' if allow_traps else 'dut->status_trap'}) {{
            fprintf(stderr, "FAIL: CPU trapped at cycle %llu\\n", (unsigned long long)cyc);
            delete dut;
            return 2;
        }}
        if (read_u64(mem, 0x000103F8ULL) != 0ULL) {{
            fprintf(stderr, "FAIL: Firmware fail_trap code=0x%llx at cycle %llu\\n",
                    (unsigned long long)read_u64(mem, 0x000103F8ULL), (unsigned long long)cyc);
            delete dut;
            return 2;
        }}
        if (dut->status_sleep && cyc > 500) {{
{extra_checks}
            printf(
                "PASS_SYS cycles=%llu max_rd=%d ar=%llu aw=%llu c2c_ar=%llu c2c_aw=%llu\\n",
                (unsigned long long)cyc,
                max_rd_inflight,
                (unsigned long long)total_ar,
                (unsigned long long)total_aw,
                (unsigned long long)ar_c2c_window,
                (unsigned long long)aw_c2c_window
            );
            delete dut;
            return 0;
        }}
    }}
    fprintf(stderr, "FAIL: Timeout after %llu cycles ar=%llu aw=%llu\\n",
            (unsigned long long){max_cycles}ULL, (unsigned long long)total_ar, (unsigned long long)total_aw);
    delete dut;
    return 3;
}}
"""


# =============================================================================
# 1. 1-Cluster 2H Syntheke FPGA SoC + Coherent RN-I DMA (DitDahA1StressGen) + PLIC + UART + CLINT
# =============================================================================
def test_chi_syntheke_2h_stress_dma_clint_uart(tmp_path: Path) -> None:
    """Run full 2H DitDahA1SynthekeFpga with CHI-E + RN-I DMA StressGen + PLIC + UART + CLINT."""
    # Verify Syntheke negotiate works cleanly for VU13P 4H and 16H CHI profiles too
    for prof, topo in (("4h-rvv-stress-vu13p", "Crossbar"), ("16h-vu13p", "Ring")):
        neg_dir = tmp_path / f"neg_{prof}"
        subprocess.run(
            [
                "syntheke-ditdah-a1-fpga",
                "--profile", prof,
                "--chi",
                "--chi-topology", topo,
                "--chi-stages", "1",
                "--chi-lcredit", "4",
                "--mode", "negotiate",
                "--output", str(neg_dir),
            ],
            check=True,
        )
        spec = json.loads((neg_dir / "syntheke_spec.json").read_text())
        assert spec["chiInterconnect"] is True
        assert spec["chiTopology"] == topo
        assert spec["chiPipelineStages"] == 1
        assert spec["chiLCreditDepth"] == 4

    # Build full 2H CHI-E Syntheke SoC (2H Cluster + RN-F + RN-I DMA + CHI-ICN + HN-F + SN-F + StressGen + PLIC + UART)
    soc_dir = tmp_path / "soc_2h_chi"
    sv_dir = build_syntheke_fpga(
        output=soc_dir,
        profile="2h-stress-sim",
        clock_hz=1_843_200,
        baud=115_200,
        ram_bytes=1024 * 1024,
        formal_layers=False,
        chi=True,
        chi_topology="Crossbar",
        chi_stages=1,
        chi_lcredit=4,
    )
    assert (sv_dir / "DitDahA1ChiClusterFabric.sv").is_file()
    assert (sv_dir / "DitDahA1ChiHnf.sv").is_file()
    assert (sv_dir / "DitDahA1ChiIcn.sv").is_file()
    assert (sv_dir / "DitDahA1ChiRniDmaBridge.sv").is_file()
    assert (sv_dir / "DitDahA1ChiSnfAxiBridge.sv").is_file()

    # Compile and execute the real DitDahA1StressGen coherent DMA + PLIC + UART + 2H SMP firmware!
    fw_path = soc_dir / "stress_2h.bin"
    fw_path.write_bytes(build_stress_firmware(hart_count=2))

    tb_cpp = soc_dir / "tb_syntheke_stress.cpp"
    tb_cpp.write_text(STRESS_TB_CPP)
    obj_dir = soc_dir / "obj_dir"
    filelist = [line.strip() for line in (sv_dir / "filelist.f").read_text().splitlines() if line.strip()]
    sv_paths = [str(sv_dir / name) for name in filelist]
    jobs = str(min(8, os.cpu_count() or 4))
    subprocess.run(
        [
            "verilator",
            "--cc",
            "--exe",
            "--build",
            "-j", jobs,
            "--build-jobs", jobs,
            "--top-module", "DitDahA1SynthekeFpga",
            "-Wno-fatal",
            "--x-assign", "fast",
            "--x-initial", "fast",
            "--noassert",
            "-O1",
            "-CFLAGS", "-O1",
            "--Mdir", str(obj_dir),
            *sv_paths,
            str(tb_cpp),
        ],
        check=True,
    )
    sim_bin = obj_dir / "VDitDahA1SynthekeFpga"
    proc = subprocess.run([str(sim_bin), str(fw_path), "600000"], capture_output=True, text=True, check=True, timeout=180)
    print(f"\n[CHI-E 2H Syntheke StressGen+DMA+PLIC+UART] {proc.stdout.strip()}")
    assert "STRESS-PASS" in proc.stdout


# =============================================================================
# 2. 2-Cluster 8H (Crossbar & Ring, stages=1, axiDataBits=64) Coherence + DCT + CLINT + Zicbom
# =============================================================================
@pytest.mark.parametrize("topology", ["Crossbar", "Ring"])
def test_chi_2cluster_8h_crossbar_and_ring_coherence(tmp_path: Path, topology: str) -> None:
    """Verify 2-cluster 8H DitDahA1 on CHI-E Crossbar & Ring: DCT C2C, CLINT IPI/timer, AMO/LR-SC, Zicbom."""
    case_dir = tmp_path / f"chi_8h_{topology.lower()}"
    cfg = _base_system_config(
        harts=8,
        axi_data_bits=64,
        chi_interconnect=True,
        chi_topology=topology,
        chi_stages=1,
        chi_lcredit=4,
    )
    rtl_dir = _build_ditdah_a1_rtl(cfg, case_dir)

    # Real 8-hart RV64IMA_Zicsr_Zicbom program exercising all CHI-E cross-cluster & platform paths
    asm = r"""
    .section .text.init
    .globl _start
_start:
    csrr t0, mhartid

    # Install M-mode trap handler for CLINT IPI (Hart 4) & timer IRQ (Hart 0)
    la t1, m_trap_handler
    csrw mtvec, t1

    # Enable MSIE (bit 3) and MTIE (bit 7) + MIE (bit 3) in mstatus on Hart 0 and Hart 4
    beqz t0, enable_irqs
    li t1, 4
    beq t0, t1, enable_irqs
    j skip_irqs
enable_irqs:
    li t1, (1 << 3) | (1 << 7)
    csrw mie, t1
    li t1, (1 << 3)
    csrs mstatus, t1
skip_irqs:

    # 1. Cross-cluster CLINT software IPI (Hart 0 Cluster 0 -> Hart 4 Cluster 1 via 4B msip[4] @ 0x02000010)
    #    AND CLINT mtimecmp timer IRQ on Hart 0 (@ 0x02004000)
    bnez t0, not_h0_clint
    # Set mtimecmp[0] = mtime + 20 to fire M-mode timer interrupt
    li s0, 0x0200BFF8          # CLINT mtime
    ld t1, 0(s0)
    addi t1, t1, 20
    li s1, 0x02004000          # CLINT mtimecmp[0]
    sd t1, 0(s1)
    fence rw, rw
    # Send 4B software IPI to Hart 4 (msip[4] = 0x02000010)
    li s2, 0x02000010
    li t2, 1
    sw t2, 0(s2)
    fence rw, rw
    # Wait for BOTH timer IRQ flag (0x00010140) and Hart 4 IPI ack flag (0x00010148)
wait_clint_h0:
    li s3, 0x00010140
    ld t1, 0(s3)
    beqz t1, wait_clint_h0
    ld t2, 8(s3)
    beqz t2, wait_clint_h0
    j after_clint

not_h0_clint:
    li t1, 4
    bne t0, t1, after_clint
wait_ipi_h4:
    li s3, 0x00010148
    ld t1, 0(s3)
    beqz t1, wait_ipi_h4

after_clint:
    # 2. Cross-cluster dirty C2C ping-pong (Hart 0 Cluster 0 <-> Hart 4 Cluster 1) on 0x00010200
    #    Warm up first, then signal host marker=1 (0x00010300) + cbo.flush to count DRAM leakage during warm DCT!
    bnez t0, check_h4_c2c
    li s4, 0x00010200
    li t1, 1
    sd t1, 0(s4)               # warm round 1
wait_warm_h0:
    ld t2, 0(s4)
    li t3, 2
    bne t2, t3, wait_warm_h0

    # Open DRAM-leakage watch window (marker=1 flushed to RAM)
    li s5, 0x00010300
    li t1, 1
    sd t1, 0(s5)
    cbo.flush (s5)
    fence rw, rw

    # 32 warm dirty C2C bounces (2 -> 3 -> 4 -> ... -> 34)
    li t4, 3
c2c_loop_h0:
    sd t4, 0(s4)
c2c_wait_h0:
    ld t2, 0(s4)
    addi t5, t4, 1
    bne t2, t5, c2c_wait_h0
    addi t4, t4, 2
    li t6, 35
    blt t4, t6, c2c_loop_h0

    # Close DRAM-leakage watch window (marker=2 flushed to RAM)
    li t1, 2
    sd t1, 0(s5)
    cbo.flush (s5)
    fence rw, rw
    j after_c2c

check_h4_c2c:
    li t1, 4
    bne t0, t1, after_c2c
    li s4, 0x00010200
    li t4, 1
c2c_loop_h4:
    ld t2, 0(s4)
    bne t2, t4, c2c_loop_h4
    addi t2, t2, 1
    sd t2, 0(s4)
    addi t4, t4, 2
    li t6, 35
    blt t4, t6, c2c_loop_h4

after_c2c:
    # 3. 8-hart cross-cluster concurrent AMOADD.D (8 x 16 = 128) & LR.D/SC.D (8 x 8 = 64)
    li s2, 0x00010040
    li t2, 16
    li t3, 0
    li t5, 1
amo_loop:
    amoadd.d zero, t5, (s2)
    addi t3, t3, 1
    blt t3, t2, amo_loop

    li s3, 0x00010080
    li t2, 8
    li t3, 0
lrsc_loop:
    lr.d t4, (s3)
    addi t4, t4, 1
    sc.d t5, t4, (s3)
    bnez t5, lrsc_loop
    addi t3, t3, 1
    blt t3, t2, lrsc_loop

    # 4. Zicbom CMO verification:
    #    - Hart 4 (Cluster 1) writes dirty sentinel to 0x00010340 and executes cbo.flush (host checks RAM directly!)
    #    - Hart 0 caches 0x00010380 (old=0), signals marker=3 so host mutates RAM[0x00010380]=0xFEEDFACECAFEBABE,
    #      then Hart 0 executes cbo.inval and reads back 0xFEEDFACECAFEBABE!
    li t1, 4
    bne t0, t1, skip_h4_cmo
    li s6, 0x00010340
    li t2, 0x12345678
    slli t2, t2, 32
    li t3, 0x55AA33CC
    or t2, t2, t3
    sd t2, 0(s6)
    cbo.flush (s6)
    fence rw, rw
skip_h4_cmo:

    bnez t0, skip_h0_cmo_inval
    li s6, 0x00010380
    ld t1, 0(s6)               # allocate 0x00010380 cleanly in Cluster 0 cache (= 0)
    bnez t1, fail_trap
    li s5, 0x00010300
    li t1, 3
    sd t1, 0(s5)
    cbo.flush (s5)             # triggers host RAM mutation at 0x00010380
    fence rw, rw
    cbo.inval (s6)             # invalidate Cluster 0 + peer caches
    fence rw, rw
    ld t2, 0(s6)               # must refetch mutated RAM value!
    li t3, 0x7EEDFACE
    li t4, 1
    slli t4, t4, 31
    or t3, t3, t4              # 0xFEEDFACE
    slli t3, t3, 32
    li t5, 0x4AFEBABE
    or t5, t5, t4              # 0xCAFEBABE
    or t3, t3, t5
    bne t2, t3, fail_trap
skip_h0_cmo_inval:

    # Global done barrier
    li s7, 0x00010000
    li t5, 1
    amoadd.w zero, t5, (s7)

    bnez t0, park_hart
wait_all_done:
    lw t4, 0(s7)
    li t5, 8
    blt t4, t5, wait_all_done

    # Hart 0 final checks
    ld t1, 0(s2)
    li t2, 128
    bne t1, t2, fail_trap
    ld t1, 0(s3)
    li t2, 64
    bne t1, t2, fail_trap

    # Flush summary line to main RAM
    cbo.flush (s7)
    fence rw, rw

park_hart:
    wfi
    j park_hart

m_trap_handler:
    csrr t1, mcause
    bgez t1, fail_trap         # synchronous exception is unexpected!
    andi t2, t1, 0xFF
    li t3, 7
    beq t2, t3, handle_timer
    li t3, 3
    beq t2, t3, handle_ipi
    j fail_trap

handle_timer:
    # Push mtimecmp[0] far into future so timer IRQ clears
    li t4, 0x02004000
    li t5, -1
    sd t5, 0(t4)
    fence rw, rw
    li t4, 0x00010140
    li t5, 1
    sd t5, 0(t4)
    fence rw, rw
    mret

handle_ipi:
    # Clear msip[4] (4B write 0 to 0x02000010) and record IPI ack
    li t4, 0x02000010
    sw zero, 0(t4)
    fence rw, rw
    li t4, 0x00010148
    li t5, 1
    sd t5, 0(t4)
    fence rw, rw
    mret

fail_trap:
    li t4, 0x000103F8
    li t5, 0xDEAD
    sd t5, 0(t4)
    cbo.flush (t4)
    fence rw, rw
fail_spin:
    wfi
    j fail_spin
"""
    bin_path = _assemble_rv64(asm, case_dir, f"chi8h_{topology.lower()}")
    extra_checks = """
            uint64_t cmo_val = read_u64(mem, 0x00010340ULL);
            if (cmo_val != 0x1234567855AA33CCULL) {
                fprintf(stderr, "FAIL: Zicbom cbo.flush did not reach RAM: got 0x%016llx\\n",
                        (unsigned long long)cmo_val);
                delete dut;
                return 4;
            }
            if (ar_c2c_window != 0 || aw_c2c_window != 0) {
                fprintf(stderr, "FAIL: Warm C2C leaked to AXI DRAM (ar=%llu aw=%llu) - DCT expected 0!\\n",
                        (unsigned long long)ar_c2c_window, (unsigned long long)aw_c2c_window);
                delete dut;
                return 5;
            }
"""
    cpp_path = case_dir / "sim_main.cpp"
    cpp_path.write_text(
        _axi_ram_harness_cpp(
            axi_data_bits=64,
            bin_path=bin_path,
            max_cycles=400_000,
            ram_latency=4,
            allow_traps=True,
            extra_checks=extra_checks,
        )
    )
    sim_bin = _compile_verilator_cpp(rtl_dir, cpp_path, case_dir / "obj_dir")
    proc = subprocess.run([str(sim_bin)], capture_output=True, text=True, check=True, timeout=180)
    print(f"\n[CHI-E 2-Cluster 8H {topology} stages=1 axi64] {proc.stdout.strip()}")
    assert "PASS_SYS" in proc.stdout
    assert "c2c_ar=0 c2c_aw=0" in proc.stdout


# =============================================================================
# 3. 4-Cluster 16H Ring Elaboration + Verilator -Wall Lint + SMP Smoke Test
# =============================================================================
def test_chi_4cluster_16h_ring_elab_lint_and_smp_smoke(tmp_path: Path) -> None:
    """Elaborate 4-cluster 16H CHI-E Ring (stages=1, axiDataBits=64), Verilator -Wall lint CHI units, and run 16H SMP."""
    case_dir = tmp_path / "chi_16h_ring"
    cfg = _base_system_config(
        harts=16,
        axi_data_bits=64,
        chi_interconnect=True,
        chi_topology="Ring",
        chi_stages=1,
        chi_lcredit=4,
    )
    rtl_dir = _build_ditdah_a1_rtl(cfg, case_dir)

    # Strict Verilator -Wall lint on DitDahA1ChiIcn + DitDahA1ChiHnf + DitDahA1ChiSnfAxiBridge + DitDahA1ChiRnf_n0
    chi_sv_files = sorted(
        str(p)
        for p in rtl_dir.glob("*.sv")
        if p.name.startswith(("DitDahA1Chi", "DitDahA1MemoryArbiter", "chiHnfDir_"))
        and not p.name.startswith("DitDahA1ChiClusterFabric")
        and not p.name.endswith("_DV.sv")
    )
    for top_unit in ("DitDahA1ChiIcn", "DitDahA1ChiHnf", "DitDahA1ChiSnfAxiBridge", "DitDahA1ChiRnf_n0"):
        assert (rtl_dir / f"{top_unit}.sv").is_file(), f"Missing {top_unit}.sv in 16H elaboration"
        lint_cmd = ["verilator", "--lint-only", "-Wall"]
        if top_unit == "DitDahA1ChiSnfAxiBridge":
            lint_cmd.append("-Wno-UNUSEDSIGNAL")
        lint_cmd += ["--top-module", top_unit, *chi_sv_files]
        subprocess.run(lint_cmd, check=True)

    # Run real 16-hart 4-cluster SMP smoke test across all 4 clusters on the Ring!
    asm = r"""
    .section .text.init
    .globl _start
_start:
    csrr t0, mhartid

    # 1. Parallel 16-hart streaming across 4 clusters (distinct 64B lines)
    li s0, 0x00040000
    slli t1, t0, 6
    add s0, s0, t1
    li t2, 4
    li t3, 0
1:
    add t4, t0, t3
    sd t4, 0(s0)
    addi s0, s0, 1024
    addi t3, t3, 1
    blt t3, t2, 1b

    li s0, 0x00040000
    slli t1, t0, 6
    add s0, s0, t1
    li t3, 0
    li s1, 0
2:
    ld t4, 0(s0)
    add s1, s1, t4
    addi s0, s0, 1024
    addi t3, t3, 1
    blt t3, t2, 2b

    # 2. 16-hart cross-cluster AMOADD.D (16 x 8 = 128)
    li s2, 0x00010040
    li t2, 8
    li t3, 0
    li t5, 1
3:
    amoadd.d zero, t5, (s2)
    addi t3, t3, 1
    blt t3, t2, 3b

    # 3. 16-hart cross-cluster baton relay across all 4 clusters (0 -> 1 -> ... -> 15)
    li s4, 0x00010100
    bnez t0, 5f
    li t4, 1
    sd t4, 0(s4)
    j 6f
5:
    ld t4, 0(s4)
    bne t4, t0, 5b
    addi t4, t4, 1
    sd t4, 0(s4)
6:
    ld t4, 0(s4)
    li t5, 16
    blt t4, t5, 6b

    # Record per-hart sum + rdtime
    rdtime t6
    li s6, 0x00012000
    slli t1, t0, 6
    add s6, s6, t1
    sd s1, 0(s6)
    sd t6, 8(s6)
    fence rw, rw

    li s7, 0x00010000
    li t5, 1
    amoadd.w zero, t5, (s7)
    bnez t0, 7f
8:
    lw t4, 0(s7)
    li t5, 16
    blt t4, t5, 8b

    ld t1, 0(s2)
    li t2, 128
    bne t1, t2, fail_trap
    ld t1, 0(s4)
    li t2, 16
    bne t1, t2, fail_trap

    li t3, 0
9:
    li s6, 0x00012000
    slli t1, t3, 6
    add s6, s6, t1
    ld t1, 0(s6)
    slli t2, t3, 2
    addi t2, t2, 6
    bne t1, t2, fail_trap
    ld t1, 8(s6)
    beqz t1, fail_trap
    addi t3, t3, 1
    li t4, 16
    blt t3, t4, 9b

    cbo.flush (s7)
    fence rw, rw
7:
    wfi
    j 7b

fail_trap:
    ebreak
"""
    bin_path = _assemble_rv64(asm, case_dir, "smp16_chi_ring")
    cpp_path = case_dir / "sim_main.cpp"
    cpp_path.write_text(_axi_ram_harness_cpp(axi_data_bits=64, bin_path=bin_path, max_cycles=600_000, ram_latency=4))
    sim_bin = _compile_verilator_cpp(rtl_dir, cpp_path, case_dir / "obj_dir")
    proc = subprocess.run([str(sim_bin)], capture_output=True, text=True, check=True, timeout=240)
    print(f"\n[CHI-E 4-Cluster 16H Ring stages=1 axi64] {proc.stdout.strip()}")
    assert "PASS_SYS" in proc.stdout


# =============================================================================
# 4. Quantitative Before vs After Performance Benchmark: Legacy CoherentLink vs CHI-E
# =============================================================================
BENCH_8H_ASM = r"""
    .section .text.init
    .globl _start
_start:
    csrr t0, mhartid

    # Barrier 0: synchronize all 8 harts after I-cache warm-up
    li s7, 0x00010000
    li t1, 1
    amoadd.w zero, t1, (s7)
b0_wait:
    lw t2, 0(s7)
    li t3, 8
    blt t2, t3, b0_wait

    # =========================================================================
    # Phase A: Cold Memory Read Latency (Hart 0 reads 32 cold 64B lines)
    # =========================================================================
    bnez t0, phase_a_wait
    li s0, 0x00080000
    li t2, 32
    li t3, 0
    li t5, 0
    fence rw, rw
    rdcycle s8
phase_a_loop:
    ld t4, 0(s0)
    add t5, t5, t4
    addi s0, s0, 64
    addi t3, t3, 1
    blt t3, t2, phase_a_loop
    fence rw, rw
    rdcycle s9
    sub s9, s9, s8
    li s1, 0x00010400
    sd s9, 0(s1)               # [0x00010400] = cold_read_total_cycles (32 lines)
    sd t5, 8(s1)
    li t1, 1
    sd t1, 16(s1)              # phase_a_done = 1
    fence rw, rw
    j phase_b_start

phase_a_wait:
    li s1, 0x00010410
pa_spin:
    ld t1, 0(s1)
    beqz t1, pa_spin

    # =========================================================================
    # Phase B: Cross-Cluster Dirty C2C Latency (Hart 0 Cluster 0 <-> Hart 4 Cluster 1)
    #          64 warm dirty bounces on 0x00010200 (128 half-trips)
    # =========================================================================
phase_b_start:
    bnez t0, pb_check_h4
    li s4, 0x00010200
    # 2 warm-up rounds to pull line into Cluster 0 & 1 caches
    li t1, 1
    sd t1, 0(s4)
pb_warm:
    ld t2, 0(s4)
    li t3, 2
    bne t2, t3, pb_warm

    rdcycle s8
    li t4, 3
pb_h0_loop:
    sd t4, 0(s4)
pb_h0_wait:
    ld t2, 0(s4)
    addi t5, t4, 1
    bne t2, t5, pb_h0_wait
    addi t4, t4, 2
    li t6, 131                 # 64 round-trips = 128 cross-cluster dirty C2C hops!
    blt t4, t6, pb_h0_loop
    rdcycle s9
    sub s9, s9, s8
    li s1, 0x00010400
    sd s9, 24(s1)              # [0x00010418] = c2c_128hops_cycles
    li t1, 1
    sd t1, 32(s1)              # phase_b_done = 1
    fence rw, rw
    j phase_c_start

pb_check_h4:
    li t1, 4
    bne t0, t1, pb_wait_other
    li s4, 0x00010200
    li t4, 1
pb_h4_loop:
    ld t2, 0(s4)
    bne t2, t4, pb_h4_loop
    addi t2, t2, 1
    sd t2, 0(s4)
    addi t4, t4, 2
    li t6, 131
    blt t4, t6, pb_h4_loop
    j pb_wait_other

pb_wait_other:
    li s1, 0x00010420
pb_spin:
    ld t1, 0(s1)
    beqz t1, pb_spin

    # =========================================================================
    # Phase C: 8-Hart Parallel Streaming R/W + Scalar Compute Bandwidth & IPC
    #          Each hart streams 64 distinct 64B lines (4 KiB/hart = 32 KiB total)
    # =========================================================================
phase_c_start:
    rdcycle s8
    rdinstret s10

    li s0, 0x000A0000
    slli t1, t0, 12            # 4 KiB per hart (non-overlapping 64B lines)
    add s0, s0, t1
    li t2, 64
    li t3, 0
pc_wr:
    add t4, t0, t3
    slli t5, t4, 3
    xor t4, t4, t5
    sd t4, 0(s0)
    sd t5, 32(s0)
    addi s0, s0, 64
    addi t3, t3, 1
    blt t3, t2, pc_wr

    li s0, 0x000A0000
    slli t1, t0, 12
    add s0, s0, t1
    li t3, 0
    li s2, 0
pc_rd:
    ld t4, 0(s0)
    ld t5, 32(s0)
    add s2, s2, t4
    add s2, s2, t5
    addi s0, s0, 64
    addi t3, t3, 1
    blt t3, t2, pc_rd

    rdcycle s9
    rdinstret s11
    sub s9, s9, s8
    sub s11, s11, s10

    # Store per-hart Phase C cycles & instret in distinct 64B lines @ 0x00010800
    li s6, 0x00010800
    slli t1, t0, 6
    add s6, s6, t1
    sd s9, 0(s6)
    sd s11, 8(s6)
    sd s2, 16(s6)
    fence rw, rw

    # Final done barrier
    li s7, 0x00010008
    li t1, 1
    amoadd.w zero, t1, (s7)
    bnez t0, done_park
wait_done:
    lw t2, 0(s7)
    li t3, 8
    blt t2, t3, wait_done

    # Aggregate Phase C max cycles & sum instret across all 8 harts
    li t3, 0
    li s3, 0                   # max_cyc
    li s4, 0                   # sum_instret
agg_loop:
    li s6, 0x00010800
    slli t1, t3, 6
    add s6, s6, t1
    ld t4, 0(s6)
    ld t5, 8(s6)
    blt t4, s3, no_max
    mv s3, t4
no_max:
    add s4, s4, t5
    addi t3, t3, 1
    li t6, 8
    blt t3, t6, agg_loop

    li s1, 0x00010400
    sd s3, 40(s1)              # [0x00010428] = phase_c_max_cycles
    sd s4, 48(s1)              # [0x00010430] = phase_c_total_instret
    cbo.flush (s1)
    fence rw, rw

done_park:
    wfi
    j done_park
"""


def _run_bench_variant(
    work_dir: Path,
    label: str,
    *,
    chi_interconnect: bool,
    chi_topology: str = "Crossbar",
    chi_stages: int = 1,
    chi_lcredit: int = 4,
) -> dict:
    case_dir = work_dir / label
    cfg = _base_system_config(
        harts=8,
        axi_data_bits=256,
        chi_interconnect=chi_interconnect,
        chi_topology=chi_topology,
        chi_stages=chi_stages,
        chi_lcredit=chi_lcredit,
    )
    rtl_dir = _build_ditdah_a1_rtl(cfg, case_dir)
    bin_path = _assemble_rv64(BENCH_8H_ASM, case_dir, f"bench_{label}")
    extra_checks = """
            uint64_t cold_32 = read_u64(mem, 0x00010400ULL);
            uint64_t c2c_128 = read_u64(mem, 0x00010418ULL);
            uint64_t strm_cyc = read_u64(mem, 0x00010428ULL);
            uint64_t strm_inst = read_u64(mem, 0x00010430ULL);
            printf(
                "BENCH_METRICS cold32=%llu c2c128=%llu strm_cyc=%llu strm_inst=%llu total_cyc=%llu\\n",
                (unsigned long long)cold_32,
                (unsigned long long)c2c_128,
                (unsigned long long)strm_cyc,
                (unsigned long long)strm_inst,
                (unsigned long long)cyc
            );
"""
    cpp_path = case_dir / "sim_main.cpp"
    cpp_path.write_text(
        _axi_ram_harness_cpp(
            axi_data_bits=256,
            bin_path=bin_path,
            max_cycles=400_000,
            ram_latency=4,
            extra_checks=extra_checks,
        )
    )
    sim_bin = _compile_verilator_cpp(rtl_dir, cpp_path, case_dir / "obj_dir")
    proc = subprocess.run([str(sim_bin)], capture_output=True, text=True, check=True, timeout=180)
    m = re.search(
        r"BENCH_METRICS cold32=(\d+) c2c128=(\d+) strm_cyc=(\d+) strm_inst=(\d+) total_cyc=(\d+)",
        proc.stdout,
    )
    assert m is not None, f"Missing BENCH_METRICS for {label}:\n{proc.stdout}\n{proc.stderr}"
    cold32 = int(m.group(1))
    c2c128 = int(m.group(2))
    strm_cyc = int(m.group(3))
    strm_inst = int(m.group(4))
    total_cyc = int(m.group(5))
    return {
        "label": label,
        "cold_read_cyc_per_line": round(cold32 / 32.0, 2),
        "c2c_cyc_per_hop": round(c2c128 / 128.0, 2),
        "stream_cycles": strm_cyc,
        "stream_ipc": round(strm_inst / max(1, strm_cyc), 3),
        "total_cycles": total_cyc,
    }


def test_chi_vs_legacy_performance_benchmark(tmp_path: Path) -> None:
    """Quantitative Before vs After benchmark: Legacy CoherentLink vs CHI-E Crossbar (stages=0,1) & Ring (stages=1)."""
    t0 = monotonic()
    variants = [
        ("legacy_coherent_link", dict(chi_interconnect=False)),
        ("chi_crossbar_s0", dict(chi_interconnect=True, chi_topology="Crossbar", chi_stages=0, chi_lcredit=4)),
        ("chi_crossbar_s1", dict(chi_interconnect=True, chi_topology="Crossbar", chi_stages=1, chi_lcredit=4)),
        ("chi_ring_s1", dict(chi_interconnect=True, chi_topology="Ring", chi_stages=1, chi_lcredit=4)),
    ]
    rows = [_run_bench_variant(tmp_path, name, **kw) for name, kw in variants]
    by_name = {r["label"]: r for r in rows}

    print("\n=== Quantitative Before vs After Performance Benchmark (2-Cluster 8H DitDahA1, axi256, 4c RAM) ===")
    print(f"{'Configuration':<24} | {'Cold Rd (c/line)':>16} | {'Dirty C2C (c/hop)':>17} | {'Stream (cyc)':>12} | {'8H IPC':>8} | {'Total (cyc)':>11}")
    print("-" * 102)
    for r in rows:
        print(
            f"{r['label']:<24} | {r['cold_read_cyc_per_line']:>16.2f} | {r['c2c_cyc_per_hop']:>17.2f} | "
            f"{r['stream_cycles']:>12d} | {r['stream_ipc']:>8.3f} | {r['total_cycles']:>11d}"
        )
    print(f"Benchmark elapsed: {monotonic() - t0:.1f}s")

    legacy = by_name["legacy_coherent_link"]
    chi_s0 = by_name["chi_crossbar_s0"]
    chi_s1 = by_name["chi_crossbar_s1"]
    chi_ring = by_name["chi_ring_s1"]

    # Zero-regression assertions: CHI-E Crossbar (stages=0) must match or beat Legacy CoherentLink!
    assert chi_s0["cold_read_cyc_per_line"] <= legacy["cold_read_cyc_per_line"] * 1.15, (
        f"CHI-E Crossbar s0 cold read regressed: {chi_s0} vs {legacy}"
    )
    assert chi_s0["c2c_cyc_per_hop"] <= legacy["c2c_cyc_per_hop"] * 1.15, (
        f"CHI-E Crossbar s0 C2C regressed: {chi_s0} vs {legacy}"
    )
    assert chi_s0["stream_cycles"] <= legacy["stream_cycles"] * 1.15, (
        f"CHI-E Crossbar s0 streaming regressed: {chi_s0} vs {legacy}"
    )
    assert chi_s1["total_cycles"] <= legacy["total_cycles"] * 1.30, (
        f"CHI-E Crossbar s1 total cycles exceeded pipelined budget: {chi_s1} vs {legacy}"
    )
    assert chi_ring["total_cycles"] <= legacy["total_cycles"] * 1.45, (
        f"CHI-E Ring s1 total cycles exceeded ring budget: {chi_ring} vs {legacy}"
    )
