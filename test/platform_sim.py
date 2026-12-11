#!/usr/bin/env python3
# SPDX-FileCopyrightText: 2026 Huang Rui <vowstar@gmail.com>
# SPDX-License-Identifier: MIT
"""End-to-end Verilator verification for platform interrupt, ACLINT, PLIC,
external SEIP RMW semantics, runtime resetVector, and hartSleep status pins.
"""

from __future__ import annotations

import argparse
import json
from pathlib import Path
import re
import shutil
import subprocess
import sys
from time import monotonic

ROOT = Path(__file__).resolve().parent.parent


def find_riscv_prefix() -> str:
    prefix = next(
        (p for p in ("riscv64-unknown-elf-", "riscv64-none-elf-", "riscv64-elf-") if shutil.which(f"{p}gcc")),
        None,
    )
    assert prefix is not None, "No riscv64 bare-metal gcc toolchain found in PATH"
    return prefix


def build_rtl(cfg: dict, top: str, out_dir: Path) -> Path:
    out_dir.mkdir(parents=True, exist_ok=True)
    cfg_path = out_dir / "config.json"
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
        cwd=ROOT,
        stdout=subprocess.DEVNULL,
    )
    return rtl_dir


def assemble_bin(case_dir: Path, name: str, asm_src: str, base_addr: int) -> Path:
    prefix = find_riscv_prefix()
    asm = case_dir / f"{name}.S"
    asm.write_text(asm_src)
    ld = case_dir / f"{name}.ld"
    ld.write_text(f"ENTRY(_start)\nSECTIONS {{ . = 0x{base_addr:x}; .text : {{ *(.text*) }} }}\n")
    elf = case_dir / f"{name}.elf"
    bin_path = case_dir / f"{name}.bin"
    subprocess.run(
        [f"{prefix}gcc", "-march=rv64imac_zicsr", "-mabi=lp64", "-nostdlib", "-T", str(ld), str(asm), "-o", str(elf)],
        check=True,
    )
    subprocess.run([f"{prefix}objcopy", "-O", "binary", str(elf), str(bin_path)], check=True)
    return bin_path


def stage_core_platform(work: Path) -> Path:
    case_dir = work / "core_platform"
    cfg = {
        "hartCount": 1,
        "axiDataBits": 64,
        "enableUserMode": True,
        "enableSupervisorMode": True,
        "enableInterrupts": True,
        "enableCounters": True,
        "enableM": True,
        "enableA": True,
        "enableC": True,
        "virtualAddressBits": 0,
        "iCacheBytes": 0,
        "dCacheBytes": 0,
        "l2CacheBytes": 0,
        "pmpEntries": 0,
        "localInterruptBase": str(0x02000000),
        "enableSupervisorExternalInterrupt": True,
        "enableAclintSswi": True,
        "asyncTimeTick": True,
        "enableExternalResetVector": True,
        "enableHartStatusPins": True,
        "memoryRegions": [
            {
                "base": "0", "size": str(0x100000),
                "readable": True, "writable": True, "executable": True,
                "atomic": True, "device": False, "dataCacheable": True,
            },
            {
                "base": str(0x02000000), "size": str(0x10000),
                "readable": True, "writable": True, "executable": False,
                "atomic": False, "device": True, "dataCacheable": False,
            },
            {
                "base": str(0x10000000), "size": str(0x1000),
                "readable": True, "writable": True, "executable": False,
                "atomic": False, "device": True, "dataCacheable": False,
            },
        ],
    }
    build_rtl(cfg, "DitDahA1", case_dir)

    # Firmware resides at runtime resetVector 0x1000 (compile-time resetVector is 0x0).
    # Mailbox at 0x10000000:
    #   write 0x1 -> ask TB to assert supervisorExternal_0 = 1
    #   write 0x2 -> ask TB to drop supervisorExternal_0 = 0
    #   write 0x3 -> firmware about to enter WFI (TB verifies hartSleep_0 == 1 then wakes via SEIP)
    #   write 0xCAFE0000 -> PASS; 0xBAD00000 | code -> FAIL
    asm = r"""
.section .text
.globl _start
_start:
    li s0, 0x10000000      # TB mailbox
    li s1, 0x02000000      # ACLINT base
    # 1. Verify booted at runtime resetVector 0x1000 (not 0x0)
    auipc t0, 0
    li t1, 0x1000
    bltu t0, t1, fail1

    # Delegate SEIP (bit 9) and SSIP (bit 1) to S-mode so sip reflects both
    li t0, (1 << 9) | (1 << 1)
    csrw mideleg, t0

    # 2. Ask TB to assert external SEIP=1 and verify Priv Spec §3.1.9 RMW non-latch
    li t0, 1
    sw t0, 0(s0)
    # Wait until mip.SEIP (bit 9) is visible
1:  csrr t1, mip
    andi t2, t1, (1 << 9)
    beqz t2, 1b

    # Verify sip.SEIP (bit 9) is also visible
    csrr t1, sip
    andi t2, t1, (1 << 9)
    beqz t2, fail2

    # Execute csrrs/csrrc RMW on mip with bit 0 (must NOT latch hw SEIP into sw SEIP!)
    li t3, 0
    csrrs t4, mip, t3      # reads OR'd SEIP=1, writes back sw-only (0) | 0 = 0
    andi t4, t4, (1 << 9)
    beqz t4, fail3
    li t3, (1 << 1)
    csrrs t4, mip, t3      # sets SSIP via RMW; must STILL NOT latch hw SEIP into sw SEIP!
    csrrc t4, mip, t3      # clears SSIP

    # Ask TB to deassert external SEIP=0
    li t0, 2
    sw t0, 0(s0)
    # Small delay then verify mip.SEIP is now 0 (proving hw SEIP was NOT latched!)
    nop; nop; nop; nop; nop; nop; nop; nop
    csrr t1, mip
    andi t2, t1, (1 << 9)
    bnez t2, fail4

    # 3. Verify ACLINT SSWI (base + 0xc000): read returns 0, write 1 sets mip.SSIP
    li t5, 0x0200c000
    lw t1, 0(t5)
    bnez t1, fail5
    li t0, 1
    sw t0, 0(t5)
    lw t1, 0(t5)           # SSWI always reads 0
    bnez t1, fail6
    csrr t1, mip
    andi t2, t1, (1 << 1)
    beqz t2, fail7
    # Clear SSIP
    li t0, (1 << 1)
    csrc mip, t0

    # 4. Verify asyncTimeTick CDC incremented mtime (base + 0xbff8) by >= 3
    li t5, 0x0200bff8
    ld t1, 0(t5)
    li t2, 3
    bltu t1, t2, fail8

    # 5. Enter WFI with mie.SEIE=1, mstatus.MIE=0 so WFI sleeps and wakes on SEIP
    li t0, (1 << 9)
    csrw mie, t0
    li t0, 3
    sw t0, 0(s0)
    wfi
    # Woke cleanly! Signal PASS
    li t0, 0xCAFE0000
    sw t0, 0(s0)
done_loop:
    j done_loop

fail1: li t0, 0xBAD00001; j fail_out
fail2: li t0, 0xBAD00002; j fail_out
fail3: li t0, 0xBAD00003; j fail_out
fail4: li t0, 0xBAD00004; j fail_out
fail5: li t0, 0xBAD00005; j fail_out
fail6: li t0, 0xBAD00006; j fail_out
fail7: li t0, 0xBAD00007; j fail_out
fail8: li t0, 0xBAD00008; j fail_out
fail_out:
    sw t0, 0(s0)
    j done_loop
"""
    assemble_bin(case_dir, "fw_platform", asm, 0x1000)

    cpp = r"""
#include "VDitDahA1.h"
#include "verilated.h"
#include <cstdint>
#include <cstdio>
#include <cstring>
#include <vector>

static std::vector<uint8_t> mem(0x100000, 0);

int main(int argc, char** argv) {
    Verilated::commandArgs(argc, argv);
    const char* bin_path = argc > 1 ? argv[1] : "fw_platform.bin";
    FILE* f = fopen(bin_path, "rb");
    if (!f) { fprintf(stderr, "Missing bin %s\n", bin_path); return 2; }
    size_t n = fread(&mem[0x1000], 1, mem.size() - 0x1000, f);
    fclose(f);
    if (n == 0) { fprintf(stderr, "Empty bin\n"); return 2; }

    VDitDahA1 dut;
    dut.reset = 1;
    dut.clock = 0;
    dut.timeTick = 0;
    dut.interrupts_0_software = 0;
    dut.interrupts_0_timer = 0;
    dut.interrupts_0_external = 0;
    dut.supervisorExternal_0 = 0;
    dut.resetVector_0 = 0x1000ULL;

    auto tick = [&]() {
        dut.clock = 0; dut.eval();
        dut.clock = 1; dut.eval();
    };

    for (int i = 0; i < 6; i++) tick();
    dut.reset = 0;

    bool rd_act = false; uint64_t rd_addr = 0; int rd_beats = 0, rd_id = 0;
    bool wr_act = false; uint64_t wr_addr = 0; int wr_id = 0; bool b_pend = false;
    bool saw_sleep = false;
    bool wfi_armed = false;
    int wfi_sleep_delay = 0;
    uint32_t result = 0;
    uint64_t last_ar = 0, last_aw = 0, ar_cnt = 0, aw_cnt = 0, w_cnt = 0;
    uint32_t last_cmd = 0;

    // Generate 5 slow async timeTick pulses (each held high 4 cycles, low 4 cycles)
    for (int cyc = 0; cyc < 40000; cyc++) {
        if (cyc >= 20 && cyc < 100) {
            dut.timeTick = (((cyc - 20) / 4) % 2 == 0) ? 1 : 0;
        } else {
            dut.timeTick = 0;
        }

        if (wfi_armed && dut.hartSleep_0) {
            saw_sleep = true;
            wfi_sleep_delay++;
            if (wfi_sleep_delay >= 4) {
                dut.supervisorExternal_0 = 1;
                wfi_armed = false;
            }
        }

        dut.axi_ar_ready = !rd_act;
        dut.axi_r_valid = rd_act;
        dut.axi_r_bits_id = rd_id;
        dut.axi_r_bits_resp = 0;
        dut.axi_r_bits_last = (rd_beats == 0) ? 1 : 0;
        uint64_t rdata = 0;
        if (rd_act && rd_addr < mem.size()) {
            memcpy(&rdata, &mem[rd_addr & ~7ULL], 8);
        }
        dut.axi_r_bits_data = rdata;

        dut.axi_aw_ready = (!wr_act && !b_pend);
        dut.axi_w_ready = wr_act;
        dut.axi_b_valid = b_pend;
        dut.axi_b_bits_resp = 0;
        dut.axi_b_bits_id = wr_id;

        dut.clock = 0; dut.eval();
        bool ar_fire = dut.axi_ar_valid && dut.axi_ar_ready;
        uint64_t ar_a = dut.axi_ar_bits_addr;
        int ar_l = dut.axi_ar_bits_len;
        int ar_i = dut.axi_ar_bits_id;
        bool r_fire = dut.axi_r_valid && dut.axi_r_ready;
        bool aw_fire = dut.axi_aw_valid && dut.axi_aw_ready;
        uint64_t aw_a = dut.axi_aw_bits_addr;
        int aw_i = dut.axi_aw_bits_id;
        bool w_fire = dut.axi_w_valid && dut.axi_w_ready;
        uint64_t w_d = dut.axi_w_bits_data;
        uint8_t w_s = dut.axi_w_bits_strb;
        bool w_last = dut.axi_w_bits_last;
        bool b_fire = dut.axi_b_valid && dut.axi_b_ready;

        dut.clock = 1; dut.eval();

        if (r_fire) {
            if (rd_beats == 0) rd_act = false;
            else { rd_beats--; rd_addr += 8; }
        }
        if (ar_fire) {
            rd_act = true; rd_addr = ar_a; rd_beats = ar_l; rd_id = ar_i;
            last_ar = ar_a; ar_cnt++;
        }
        if (b_fire) b_pend = false;
        if (aw_fire) { wr_act = true; wr_addr = aw_a; wr_id = aw_i; last_aw = aw_a; aw_cnt++; }
        if (w_fire) {
            w_cnt++;
            if (wr_addr == 0x10000000ULL) {
                uint32_t cmd = (uint32_t)(w_d & 0xffffffffULL);
                last_cmd = cmd;
                if (cmd == 1) dut.supervisorExternal_0 = 1;
                else if (cmd == 2) dut.supervisorExternal_0 = 0;
                else if (cmd == 3) { wfi_armed = true; wfi_sleep_delay = 0; }
                else if (cmd == 0xCAFE0000U || (cmd & 0xFFF00000U) == 0xBAD00000U) result = cmd;
            } else if (wr_addr < mem.size()) {
                uint64_t base = wr_addr & ~7ULL;
                for (int b = 0; b < 8; b++) {
                    if ((w_s >> b) & 1) mem[base + b] = (uint8_t)((w_d >> (b * 8)) & 0xff);
                }
            }
            if (w_last) { wr_act = false; b_pend = true; }
            else wr_addr += 8;
        }
        if (result == 0xCAFE0000U) {
            if (!saw_sleep) { fprintf(stderr, "FAIL: hartSleep_0 never asserted during WFI\n"); return 3; }
            printf("PASS_CORE_PLATFORM cycles=%d saw_sleep=1\n", cyc);
            return 0;
        }
        if ((result & 0xFFF00000U) == 0xBAD00000U) {
            fprintf(stderr, "FAIL_CORE_PLATFORM code=0x%08x cycles=%d\n", result, cyc);
            return 4;
        }
    }
    fprintf(stderr, "FAIL_CORE_PLATFORM timeout ar_cnt=%llu last_ar=0x%llx aw_cnt=%llu last_aw=0x%llx w_cnt=%llu last_cmd=0x%x wfi_armed=%d saw_sleep=%d sleep=%d\n",
            (unsigned long long)ar_cnt, (unsigned long long)last_ar, (unsigned long long)aw_cnt, (unsigned long long)last_aw,
            (unsigned long long)w_cnt, last_cmd, (int)wfi_armed, (int)saw_sleep, (int)dut.hartSleep_0);
    return 5;
}
"""
    (case_dir / "sim_main.cpp").write_text(cpp)
    return case_dir


def stage_plic_unit(work: Path) -> Path:
    case_dir = work / "plic_unit"
    cfg = {
        "hartCount": 2,
        "enableInterrupts": True,
        "enableUserMode": True,
        "enableSupervisorMode": True,
        "plicSources": 6,
        "plicPriorityBits": 3,
        "memoryRegions": [
            {
                "base": "0", "size": str(0x100000),
                "readable": True, "writable": True, "executable": True,
                "atomic": True, "device": False, "dataCacheable": True,
            },
        ],
    }
    build_rtl(cfg, "DitDahA1Plic", case_dir)
    cpp = r"""
#include "VDitDahA1Plic.h"
#include "verilated.h"
#include <cstdint>
#include <cstdio>

int main(int argc, char** argv) {
    Verilated::commandArgs(argc, argv);
    VDitDahA1Plic dut;
    dut.reset = 1;
    dut.clock = 0;
    dut.sourceIrq = 0;
    dut.edgeTriggered = 0;
    dut.memory_request_valid = 0;
    dut.memory_response_ready = 1;
    auto step = [&]() {
        dut.clock = 0; dut.eval();
        dut.clock = 1; dut.eval();
    };
    for (int i = 0; i < 4; i++) step();
    dut.reset = 0;

    auto mmio = [&](uint64_t addr, bool write, uint32_t wdata, bool& fault) -> uint32_t {
        dut.memory_request_valid = 1;
        dut.memory_request_bits_address = addr;
        dut.memory_request_bits_data = wdata;
        dut.memory_request_bits_size = 2;
        dut.memory_request_bits_mask = 0xf;
        dut.memory_request_bits_write = write ? 1 : 0;
        dut.memory_request_bits_fetch = 0;
        dut.memory_request_bits_privileged = 1;
        dut.memory_request_bits_atomic = 0;
        dut.memory_request_bits_tag = 1;
        step();
        dut.memory_request_valid = 0;
        for (int t = 0; t < 16; t++) {
            dut.clock = 0; dut.eval();
            if (dut.memory_response_valid) {
                uint32_t rv = (uint32_t)(dut.memory_response_bits_data & 0xffffffffULL);
                fault = dut.memory_response_bits_fault != 0;
                dut.clock = 1; dut.eval();
                return rv;
            }
            dut.clock = 1; dut.eval();
        }
        fault = true;
        return 0;
    };

    bool flt = false;
    // Set priorities: src1=5, src2=3, src4=5; src0 must remain 0
    mmio(0x000000, true, 7, flt);
    uint32_t p0 = mmio(0x000000, false, 0, flt);
    if (flt || p0 != 0) { fprintf(stderr, "FAIL src0 prio=%u\n", p0); return 1; }
    mmio(0x000004, true, 5, flt);
    mmio(0x000008, true, 3, flt);
    mmio(0x000010, true, 5, flt);
    // Enable src1, src2, src4 for ctx 0 (hart0 M) and ctx 1 (hart0 S)
    mmio(0x002000, true, (1u << 1) | (1u << 2) | (1u << 4), flt);
    mmio(0x002080, true, (1u << 1) | (1u << 2) | (1u << 4), flt);
    // Threshold ctx0 = 2, ctx1 = 4
    mmio(0x200000, true, 2, flt);
    mmio(0x201000, true, 4, flt);

    // Assert src1 (edge) and src4 (level), both prio 5
    dut.edgeTriggered = (1u << 0); // src1 = bit 0 is edge-triggered
    dut.sourceIrq = (1u << 0) | (1u << 3); // src1 + src4
    step();
    step();
    if (!dut.meip_0 || !dut.seip_0) {
        fprintf(stderr, "FAIL notify expected meip_0=%d seip_0=%d\n", dut.meip_0, dut.seip_0);
        return 2;
    }

    // Set ctx0 threshold to MAX (7) so meip_0 drops to 0, then verify PLIC §7 polling claim STILL returns src1!
    mmio(0x200000, true, 7, flt);
    step();
    if (dut.meip_0 != 0) { fprintf(stderr, "FAIL meip_0 should mask at thresh=7\n"); return 3; }
    uint32_t c1 = mmio(0x200004, false, 0, flt);
    if (flt || c1 != 1) { fprintf(stderr, "FAIL PLIC §7 poll claim got %u exp 1\n", c1); return 4; }

    // Next claim from ctx1 must return src4 (tie-break already gave src1 first)
    uint32_t c2 = mmio(0x201004, false, 0, flt);
    if (flt || c2 != 4) { fprintf(stderr, "FAIL second claim got %u exp 4\n", c2); return 5; }

    // Complete src1 (edge, still high -> must NOT re-pend) and src4 (level, still high -> MUST re-pend)
    mmio(0x200004, true, 1, flt);
    mmio(0x201004, true, 4, flt);
    step();
    step();
    uint32_t c3 = mmio(0x201004, false, 0, flt);
    if (flt || c3 != 4) { fprintf(stderr, "FAIL level re-pend got %u exp 4\n", c3); return 6; }
    // Drop src4 and complete -> next claim must be 0
    dut.sourceIrq = (1u << 0);
    mmio(0x201004, true, 4, flt);
    step();
    uint32_t c4 = mmio(0x201004, false, 0, flt);
    if (flt || c4 != 0) { fprintf(stderr, "FAIL edge should not re-pend got %u\n", c4); return 7; }

    printf("PASS_PLIC_UNIT poll_claim=1 tie_break=1 edge_vs_level=1\n");
    return 0;
}
"""
    (case_dir / "sim_main.cpp").write_text(cpp)
    return case_dir


def main() -> int:
    ap = argparse.ArgumentParser(description="Stage or run Verilator platform interrupt & PLIC end-to-end tests.")
    ap.add_argument("--work-dir", default="result/platform-sim")
    ap.add_argument("--stage-only", action="store_true")
    args = ap.parse_args()
    t0 = monotonic()
    work = Path(args.work_dir)
    work.mkdir(parents=True, exist_ok=True)
    c_dir = stage_core_platform(work)
    p_dir = stage_plic_unit(work)
    if args.stage_only:
        print(json.dumps({"staged": True, "cases": [c_dir.name, p_dir.name], "seconds": round(monotonic() - t0, 2)}))
        return 0
    for name, top, d, extra in (
        ("core_platform", "DitDahA1", c_dir, [str(c_dir / "fw_platform.bin")]),
        ("plic_unit", "DitDahA1Plic", p_dir, []),
    ):
        svs = [str(p) for p in sorted((d / "rtl").glob("*.sv")) if not p.name.endswith("_DV.sv") and not p.name.startswith("ref_")]
        obj = d / "obj_dir"
        subprocess.run(
            ["verilator", "--cc", "--exe", "--build", "-j", "2", "--build-jobs", "2",
             "--top-module", top, "-Wno-fatal", "-Wno-WIDTHEXPAND", "-Wno-WIDTHTRUNC", "-Wno-SELRANGE",
             "--x-assign", "fast", "--x-initial", "fast", "--noassert", "--Mdir", str(obj), *svs, str(d / "sim_main.cpp")],
            check=True, stdout=subprocess.DEVNULL,
        )
        run = subprocess.run([str(obj / f"V{top}"), *extra], capture_output=True, text=True, check=True, timeout=60)
        print(run.stdout.strip())
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
