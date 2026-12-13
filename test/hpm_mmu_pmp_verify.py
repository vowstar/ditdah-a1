#!/usr/bin/env python3
# SPDX-FileCopyrightText: 2026 Huang Rui <vowstar@gmail.com>
# SPDX-License-Identifier: MIT
"""Targeted verification for 32-entry PMP, L2 STLB + 9-bit ASID, persistent VTLB, and HPM events."""

from __future__ import annotations

import argparse
import json
import os
from pathlib import Path
import re
import shlex
import shutil
import subprocess
import sys
from time import monotonic
from typing import Any

ROOT = Path(__file__).resolve().parent.parent

RAM_BASE = 0x80000000
RAM_SIZE = 0x00800000  # 8 MiB
MMIO_BASE = 0x10000000
MMIO_SIZE = 0x00010000  # 64 KiB
PT_BASE = 0x80100000
PT_END = 0x80140000


def full_soc_config() -> dict[str, Any]:
    return {
        "resetVector": str(RAM_BASE),
        "hartCount": 1,
        "physicalAddressBits": 56,
        "virtualAddressBits": 48,
        "tlbEntries": 0,
        "iTlbEntries": 8,
        "dTlbEntries": 8,
        "l2TlbEntries": 32,
        "asidBits": 9,
        "iCacheBytes": 8192,
        "enableBurstRefill": True,
        "dCacheBytes": 8192,
        "dCacheWays": 2,
        "dCacheRefillBytes": 64,
        "dCacheWriteback": True,
        "l2CacheBytes": 0,
        "axiDataBits": 512,
        "pmpEntries": 32,
        "issueWidth": 3,
        "loadQueueEntries": 2,
        "fabricReadSlots": 2,
        "enableM": True,
        "enableA": True,
        "enableC": True,
        "floatingPointBits": 64,
        "enableZba": True,
        "enableZbb": True,
        "enableZbs": True,
        "enableZicbom": True,
        "enableZicboz": True,
        "enableMisaligned": True,
        "enableVector": True,
        "vectorVlen": 512,
        "vectorDlen": 512,
        "vectorQueueEntries": 8,
        "vectorMemBits": 512,
        "vectorFmaPipes": 1,
        "enableCounters": True,
        "hpmCounters": 17,
        "enableSstc": True,
        "enableInterrupts": True,
        "enableUserMode": True,
        "enableSupervisorMode": True,
        "enableHypervisorMode": False,
        "enableSvinval": True,
        "enableSvpbmt": True,
        "enableSvnapot": True,
        "enableSsnpm": True,
        "enableBranchPrediction": True,
        "branchPredictorEntries": 64,
        "enableTrace": False,
        "memoryRegions": [
            {
                "base": str(MMIO_BASE),
                "size": str(MMIO_SIZE),
                "readable": True,
                "writable": True,
                "executable": False,
                "atomic": False,
                "device": True,
                "dataCacheable": False,
            },
            {
                "base": str(RAM_BASE),
                "size": str(RAM_SIZE),
                "readable": True,
                "writable": True,
                "executable": True,
                "atomic": True,
                "device": False,
                "dataCacheable": True,
            },
        ],
    }


def formal_unit_configs() -> list[tuple[str, str, dict[str, Any], list[tuple[str, str, int, bool, bool]]]]:
    ram = [
        {
            "base": str(RAM_BASE),
            "size": str(RAM_SIZE),
            "readable": True,
            "writable": True,
            "executable": True,
            "atomic": True,
            "device": False,
            "dataCacheable": True,
        }
    ]
    csr_cfg = {
        "resetVector": str(RAM_BASE),
        "hartCount": 1,
        "virtualAddressBits": 0,
        "iCacheBytes": 0,
        "dCacheBytes": 0,
        "l2CacheBytes": 0,
        "pmpEntries": 32,
        "enableCounters": True,
        "hpmCounters": 4,
        "enableInterrupts": True,
        "enableUserMode": True,
        "enableSupervisorMode": True,
        "memoryRegions": ram,
    }
    lsu_cfg = {
        "resetVector": str(RAM_BASE),
        "hartCount": 1,
        "virtualAddressBits": 0,
        "iCacheBytes": 0,
        "dCacheBytes": 0,
        "l2CacheBytes": 0,
        "pmpEntries": 32,
        "enableM": False,
        "enableA": False,
        "enableUserMode": True,
        "memoryRegions": ram,
    }
    trans_cfg = {
        "resetVector": str(RAM_BASE),
        "hartCount": 1,
        "virtualAddressBits": 48,
        "iTlbEntries": 8,
        "dTlbEntries": 8,
        "l2TlbEntries": 16,
        "asidBits": 9,
        "iCacheBytes": 0,
        "dCacheBytes": 0,
        "l2CacheBytes": 0,
        "pmpEntries": 0,
        "enableM": False,
        "enableA": False,
        "enableInterrupts": True,
        "enableUserMode": True,
        "enableSupervisorMode": True,
        "enableSvinval": True,
        "memoryRegions": ram,
    }
    vlsu_cfg = {
        "resetVector": str(RAM_BASE),
        "hartCount": 1,
        "axiDataBits": 512,
        "virtualAddressBits": 39,
        "iCacheBytes": 0,
        "dCacheBytes": 0,
        "l2CacheBytes": 0,
        "pmpEntries": 0,
        "floatingPointBits": 64,
        "enableVector": True,
        "vectorVlen": 512,
        "vectorDlen": 512,
        "vectorMemBits": 512,
        "enableInterrupts": True,
        "enableUserMode": True,
        "enableSupervisorMode": True,
        "memoryRegions": ram,
    }
    # (name, top, cfg, [(tag, mode, depth, safety, cover)])
    return [
        ("csr_pmp32", "DitDahA1Csr", csr_cfg, [
            ("csr_pmp32_prove", "prove", 4, True, False),
            ("csr_pmp32_cover", "cover", 6, False, True),
        ]),
        ("lsu_pmp32", "DitDahA1Lsu", lsu_cfg, [
            ("lsu_pmp32_prove", "prove", 4, True, False),
            ("lsu_pmp32_cover", "cover", 6, False, True),
        ]),
        ("trans_stlb", "DitDahA1Translation", trans_cfg, [
            ("trans_stlb_bmc", "bmc", 8, True, False),
            ("trans_stlb_cover", "cover", 12, False, True),
        ]),
        ("vlsu_vtlb", "DitDahA1VectorLsu", vlsu_cfg, [
            ("vlsu_vtlb_prove", "prove", 6, True, False),
            ("vlsu_vtlb_cover", "cover", 22, False, True),
        ]),
    ]


def depth_unit_configs() -> list[tuple[str, str, str, dict[str, Any], int, int]]:
    ram = [
        {
            "base": str(RAM_BASE),
            "size": str(RAM_SIZE),
            "readable": True,
            "writable": True,
            "executable": True,
            "atomic": True,
            "device": False,
            "dataCacheable": True,
        }
    ]
    pmp32_cfg = {
        "resetVector": str(RAM_BASE),
        "hartCount": 1,
        "physicalAddressBits": 56,
        "virtualAddressBits": 0,
        "iCacheBytes": 0,
        "dCacheBytes": 0,
        "l2CacheBytes": 0,
        "pmpEntries": 32,
        "enableUserMode": True,
        "memoryRegions": ram,
    }
    trans32_cfg = {
        "resetVector": str(RAM_BASE),
        "hartCount": 1,
        "physicalAddressBits": 56,
        "virtualAddressBits": 48,
        "iTlbEntries": 8,
        "dTlbEntries": 8,
        "l2TlbEntries": 32,
        "asidBits": 9,
        "iCacheBytes": 0,
        "dCacheBytes": 0,
        "l2CacheBytes": 0,
        "pmpEntries": 0,
        "enableInterrupts": True,
        "enableUserMode": True,
        "enableSupervisorMode": True,
        "enableSvinval": True,
        "memoryRegions": ram,
    }
    csr17_cfg = {
        "resetVector": str(RAM_BASE),
        "hartCount": 1,
        "physicalAddressBits": 56,
        "virtualAddressBits": 48,
        "asidBits": 9,
        "iCacheBytes": 0,
        "dCacheBytes": 0,
        "l2CacheBytes": 0,
        "pmpEntries": 32,
        "enableCounters": True,
        "hpmCounters": 17,
        "enableSstc": True,
        "enableInterrupts": True,
        "enableUserMode": True,
        "enableSupervisorMode": True,
        "memoryRegions": ram,
    }
    vlsu32_cfg = {
        "resetVector": str(RAM_BASE),
        "hartCount": 1,
        "physicalAddressBits": 56,
        "virtualAddressBits": 48,
        "iCacheBytes": 0,
        "dCacheBytes": 0,
        "l2CacheBytes": 0,
        "pmpEntries": 32,
        "axiDataBits": 128,
        "floatingPointBits": 64,
        "enableVector": True,
        "vectorVlen": 128,
        "vectorDlen": 128,
        "vectorMemBits": 128,
        "enableInterrupts": True,
        "enableUserMode": True,
        "enableSupervisorMode": True,
        "memoryRegions": ram,
    }
    # (name, build_top, yosys_top, cfg, max_gates, max_lut6)
    return [
        ("pmp32", "DitDahA1Lsu", "DitDahA1Pmp", pmp32_cfg, 42, 11),
        ("translation_stlb32", "DitDahA1Translation", "DitDahA1Translation", trans32_cfg, 40, 11),
        ("csr_pmp32_hpm17", "DitDahA1Csr", "DitDahA1Csr", csr17_cfg, 40, 11),
        ("vlsu_vtlb_pmp32", "DitDahA1VectorLsu", "DitDahA1VectorLsu", vlsu32_cfg, 40, 11),
    ]


SIM_MAIN_CPP = r"""// SPDX-FileCopyrightText: 2026 Huang Rui <vowstar@gmail.com>
// SPDX-License-Identifier: MIT
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <fstream>
#include <iostream>
#include <map>
#include <string>
#include <vector>

#include "VDitDahA1.h"
#include "verilated.h"

static constexpr uint64_t RAM_BASE  = 0x80000000ULL;
static constexpr uint64_t RAM_SIZE  = 0x00800000ULL;
static constexpr uint64_t MMIO_BASE = 0x10000000ULL;
static constexpr uint64_t MMIO_SIZE = 0x00010000ULL;
static constexpr uint64_t PT_BASE   = 0x80100000ULL;
static constexpr uint64_t PT_END    = 0x80140000ULL;

struct ReadTxn {
    bool active = false;
    uint64_t addr = 0;
    uint32_t id = 0;
    uint32_t len = 0;
    uint32_t beat = 0;
    uint32_t size = 6;
    bool lock = false;
};

struct WriteTxn {
    bool aw_got = false;
    uint64_t addr = 0;
    uint32_t id = 0;
    uint32_t len = 0;
    uint32_t beat = 0;
    uint32_t size = 6;
    bool lock = false;
    bool b_valid = false;
    uint32_t b_id = 0;
    bool b_lock = false;
};

int main(int argc, char** argv) {
    Verilated::commandArgs(argc, argv);
    if (argc < 2) {
        std::fprintf(stderr, "usage: %s <binary.bin> [max_cycles]\n", argv[0]);
        return 2;
    }
    const uint64_t max_cycles = (argc >= 3) ? std::strtoull(argv[2], nullptr, 0) : 2000000ULL;
    std::vector<uint8_t> ram(RAM_SIZE, 0);
    {
        std::ifstream f(argv[1], std::ios::binary);
        if (!f) {
            std::fprintf(stderr, "cannot open binary: %s\n", argv[1]);
            return 2;
        }
        f.read(reinterpret_cast<char*>(ram.data()), static_cast<std::streamsize>(RAM_SIZE));
    }

    auto* dut = new VDitDahA1;
    dut->clock_clock = 0;
    dut->reset_reset = 1;
    dut->timeValue_value = 0;
    dut->meip_lines = 0;
    dut->msip_lines = 0;
    dut->mtip_lines = 0;
    dut->axi_ar_ready = 0;
    dut->axi_aw_ready = 0;
    dut->axi_w_ready = 0;
    dut->axi_r_valid = 0;
    dut->axi_r_bits_resp = 0;
    dut->axi_r_bits_id = 0;
    dut->axi_r_bits_last = 0;
    dut->axi_b_valid = 0;
    dut->axi_b_bits_resp = 0;
    dut->axi_b_bits_id = 0;

    auto tick = [&]() {
        dut->clock_clock = 0;
        dut->eval();
        dut->clock_clock = 1;
        dut->eval();
    };

    for (int i = 0; i < 8; ++i) tick();
    dut->reset_reset = 0;

    ReadTxn rtx;
    WriteTxn wtx;
    uint64_t pte_read_count = 0;
    uint64_t pending_metric_tag = 0;
    std::map<uint64_t, uint64_t> metrics;
    bool finished = false;
    uint64_t exit_code = 0;
    uint64_t cycles = 0;

    auto read_beat = [&](uint64_t beat_addr) {
        uint32_t words[16] = {0};
        uint64_t aligned = beat_addr & ~63ULL;
        if (aligned >= RAM_BASE && aligned + 64 <= RAM_BASE + RAM_SIZE) {
            uint64_t off = aligned - RAM_BASE;
            std::memcpy(words, ram.data() + off, 64);
        } else if (beat_addr >= MMIO_BASE && beat_addr < MMIO_BASE + MMIO_SIZE) {
            uint64_t off = beat_addr - aligned;
            uint64_t val = 0;
            if ((beat_addr & ~7ULL) == MMIO_BASE + 8) {
                val = pte_read_count;
            }
            uint8_t buf[64] = {0};
            if (off + 8 <= 64) std::memcpy(buf + off, &val, 8);
            std::memcpy(words, buf, 64);
        }
        for (int w = 0; w < 16; ++w) dut->axi_r_bits_data[w] = words[w];
    };

    auto write_beat = [&](uint64_t beat_addr, const uint32_t* data, uint64_t strb) {
        if (beat_addr >= RAM_BASE && beat_addr + 64 <= RAM_BASE + RAM_SIZE) {
            uint64_t off = (beat_addr & ~63ULL) - RAM_BASE;
            const uint8_t* bytes = reinterpret_cast<const uint8_t*>(data);
            for (int b = 0; b < 64; ++b) {
                if ((strb >> b) & 1ULL) ram[off + b] = bytes[b];
            }
        } else if (beat_addr >= MMIO_BASE && beat_addr < MMIO_BASE + MMIO_SIZE) {
            const uint8_t* bytes = reinterpret_cast<const uint8_t*>(data);
            uint64_t aligned = beat_addr & ~63ULL;
            for (int reg_off = 0; reg_off < 64; reg_off += 8) {
                uint8_t mask8 = static_cast<uint8_t>((strb >> reg_off) & 0xffULL);
                if (mask8 == 0) continue;
                uint64_t reg_addr = aligned + reg_off;
                uint64_t val = 0;
                std::memcpy(&val, bytes + reg_off, 8);
                if (reg_addr == MMIO_BASE + 0) {
                    finished = true;
                    exit_code = val;
                } else if (reg_addr == MMIO_BASE + 0x10) {
                    pte_read_count = 0;
                } else if (reg_addr == MMIO_BASE + 0x18) {
                    pending_metric_tag = val;
                } else if (reg_addr == MMIO_BASE + 0x20) {
                    metrics[pending_metric_tag] = val;
                }
            }
        }
    };

    for (cycles = 0; cycles < max_cycles && !finished; ++cycles) {
        dut->timeValue_value = cycles;
        dut->axi_ar_ready = (!rtx.active) ? 1 : 0;
        dut->axi_aw_ready = (!wtx.aw_got && !wtx.b_valid) ? 1 : 0;
        dut->axi_w_ready  = (wtx.aw_got && !wtx.b_valid) ? 1 : 0;

        if (rtx.active) {
            uint64_t step = 1ULL << rtx.size;
            uint64_t baddr = rtx.addr + static_cast<uint64_t>(rtx.beat) * step;
            read_beat(baddr);
            dut->axi_r_valid = 1;
            dut->axi_r_bits_id = rtx.id;
            dut->axi_r_bits_resp = (rtx.lock && baddr >= RAM_BASE && baddr < RAM_BASE + RAM_SIZE) ? 1 : 0;
            dut->axi_r_bits_last = (rtx.beat == rtx.len) ? 1 : 0;
        } else {
            dut->axi_r_valid = 0;
            dut->axi_r_bits_last = 0;
        }

        dut->axi_b_valid = wtx.b_valid ? 1 : 0;
        dut->axi_b_bits_id = wtx.b_id;
        dut->axi_b_bits_resp = wtx.b_lock ? 1 : 0;

        dut->clock_clock = 0;
        dut->eval();

        bool ar_fire = dut->axi_ar_valid && dut->axi_ar_ready;
        bool r_fire  = dut->axi_r_valid && dut->axi_r_ready;
        bool aw_fire = dut->axi_aw_valid && dut->axi_aw_ready;
        bool w_fire  = dut->axi_w_valid && dut->axi_w_ready;
        bool b_fire  = dut->axi_b_valid && dut->axi_b_ready;

        uint64_t ar_addr = dut->axi_ar_bits_addr;
        uint32_t ar_id   = dut->axi_ar_bits_id;
        uint32_t ar_len  = dut->axi_ar_bits_len;
        uint32_t ar_size = dut->axi_ar_bits_size;
        bool     ar_lock = dut->axi_ar_bits_lock != 0;
        uint64_t aw_addr = dut->axi_aw_bits_addr;
        uint32_t aw_id   = dut->axi_aw_bits_id;
        uint32_t aw_len  = dut->axi_aw_bits_len;
        uint32_t aw_size = dut->axi_aw_bits_size;
        bool     aw_lock = dut->axi_aw_bits_lock != 0;
        uint32_t w_data[16];
        for (int w = 0; w < 16; ++w) w_data[w] = dut->axi_w_bits_data[w];
        uint64_t w_strb = dut->axi_w_bits_strb;
        bool w_last = dut->axi_w_bits_last;

        dut->clock_clock = 1;
        dut->eval();

        if (r_fire) {
            uint64_t step = 1ULL << rtx.size;
            uint64_t baddr = rtx.addr + static_cast<uint64_t>(rtx.beat) * step;
            if (baddr >= PT_BASE && baddr < PT_END) {
                pte_read_count++;
            }
            if (rtx.beat == rtx.len) rtx.active = false;
            else rtx.beat++;
        }
        if (ar_fire) {
            rtx.active = true;
            rtx.addr = ar_addr;
            rtx.id = ar_id;
            rtx.len = ar_len;
            rtx.beat = 0;
            rtx.size = ar_size;
            rtx.lock = ar_lock;
        }
        if (b_fire) {
            wtx.b_valid = false;
        }
        if (w_fire) {
            uint64_t step = 1ULL << wtx.size;
            uint64_t baddr = wtx.addr + static_cast<uint64_t>(wtx.beat) * step;
            write_beat(baddr, w_data, w_strb);
            if (w_last || wtx.beat == wtx.len) {
                wtx.aw_got = false;
                wtx.b_valid = true;
                wtx.b_id = wtx.id;
                wtx.b_lock = wtx.lock && (wtx.addr >= RAM_BASE && wtx.addr < RAM_BASE + RAM_SIZE);
            } else {
                wtx.beat++;
            }
        }
        if (aw_fire) {
            wtx.aw_got = true;
            wtx.addr = aw_addr;
            wtx.id = aw_id;
            wtx.len = aw_len;
            wtx.beat = 0;
            wtx.size = aw_size;
            wtx.lock = aw_lock;
        }
    }

    std::printf("{\"finished\": %s, \"exit_code\": %llu, \"cycles\": %llu, \"last_ar\": %llu, \"metrics\": {",
                finished ? "true" : "false",
                static_cast<unsigned long long>(exit_code),
                static_cast<unsigned long long>(cycles),
                static_cast<unsigned long long>(rtx.addr));
    bool first = true;
    for (const auto& kv : metrics) {
        if (!first) std::printf(", ");
        first = false;
        std::printf("\"%llu\": %llu",
                    static_cast<unsigned long long>(kv.first),
                    static_cast<unsigned long long>(kv.second));
    }
    std::printf("}}\n");
    delete dut;
    return (finished && exit_code == 1) ? 0 : 1;
}
"""

TEST_ASM = r"""/* SPDX-FileCopyrightText: 2026 Huang Rui <vowstar@gmail.com> */
/* SPDX-License-Identifier: MIT */
.option norelax
.section .text.init, "ax", @progbits
.globl _start

.equ MMIO_BASE,       0x10000000
.equ MMIO_EXIT,       0x10000000
.equ MMIO_PTE_READ,   0x10000008
.equ MMIO_PTE_RESET,  0x10000010
.equ MMIO_METRIC_TAG, 0x10000018
.equ MMIO_METRIC_VAL, 0x10000020

/* Physical layout inside 8 MiB RAM (0x80000000 .. 0x80800000) */
.equ RAM_BASE,        0x80000000
.equ PMP_LOCK_PAGE,   0x80020000   /* 4 KiB locked deny test page (entry 29) */
.equ PMP_DENY_PAGE,   0x80024000   /* 4 KiB deny test page (entry 30), entry 0 allows +0..+7 */
.equ SCRATCH_AMO,     0x80028000   /* AMO / LR-SC scratch */

/* Page tables inside [0x80100000, 0x80140000) (monitored by AXI PTE counter) */
.equ PT_ROOT_A,       0x80100000
.equ PT_L1_A,         0x80101000
.equ PT_L0_A,         0x80102000
.equ PT_ROOT_B,       0x80104000
.equ PT_L1_B,         0x80105000
.equ PT_L0_B,         0x80106000

/* Data page pools */
.equ PA_POOL_A,       0x80300000   /* 16 pages for ASID A (0x155) */
.equ PA_POOL_B,       0x80320000   /* 16 pages for ASID B (0x055) */
.equ PA_GLOB_1,       0x80340000   /* Global page target 1 */
.equ PA_GLOB_2,       0x80341000   /* Global page target 2 */
.equ PA_REMAP_NEW,    0x80342000   /* Remapped page target */
.equ PA_RO_PAGE,      0x80343000   /* Read-only page for VTLB store-fault check */
.equ PA_VEC_BASE,     0x80350000   /* 8 vector test pages */
.equ PA_THRASH_BASE,  0x80360000   /* 10 scalar thrash pages */
.equ PA_SUPER_2M,     0x80400000   /* 2 MiB aligned superpage */

/* Virtual addresses (Sv39) */
.equ VA_POOL,         0x00100000   /* 16 pages: VPN0 = 0x100..0x10f */
.equ VA_GLOB,         0x00120000   /* Global page: VPN0 = 0x120 */
.equ VA_RO,           0x00121000   /* Read-only page: VPN0 = 0x121 */
.equ VA_VEC,          0x00130000   /* 8 vector pages: VPN0 = 0x130..0x137 */
.equ VA_THRASH,       0x00140000   /* 10 thrash pages: VPN0 = 0x140..0x149 */
.equ VA_SUPER_2M,     0x00200000   /* 2 MiB superpage: VPN1 = 1 */

.equ ASID_A,          0x155        /* 9-bit ASID (bit 8 set, low 4 bits = 0x5) */
.equ ASID_B,          0x055        /* 9-bit ASID (bit 8 clear, SAME low 4 bits = 0x5!) */

/* Macro: log metric (tag_imm, reg_val) — uses a4/a5 only */
.macro LOG_METRIC tag, valreg
    li a4, MMIO_METRIC_TAG
    li a5, \tag
    sd a5, 0(a4)
    li a4, MMIO_METRIC_VAL
    sd \valreg, 0(a4)
.endm

/* Macro: add 4096 to register */
.macro ADD4K reg
    li a6, 4096
    add \reg, \reg, a6
.endm

/* Macro: fail with code */
.macro FAIL code
    li t0, \code
    j fail_exit
.endm

_start:
    /* Set up M-mode trap handler */
    la t0, m_trap_handler
    csrw mtvec, t0
    csrw mie, zero
    csrw mip, zero
    csrw mideleg, zero
    csrw medeleg, zero

    /* Enable FP (FS=Initial) and Vector (VS=Initial) in mstatus */
    li t0, (1 << 13) | (1 << 9)
    csrs mstatus, t0

    /* Allow S/U access to counters + Zicbom/Zicboz + Sstc */
    li t0, 0xfffff
    csrw mcounteren, t0
    csrw scounteren, t0
    li t0, (1 << 63) | 0xf0
    csrw menvcfg, t0
    li t0, 0xf0
    csrw senvcfg, t0

    /* =====================================================================
     * SECTION 1: 32-ENTRY PMP (entries 0, 28, 29, 30, 31; priority & lock)
     * ===================================================================== */
    /* Seed test words in M-mode before PMP lock */
    li t0, PMP_DENY_PAGE
    li t1, 0x1122334455667788
    sd t1, 0(t0)
    li t1, 0x8877665544332211
    sd t1, 64(t0)
    li t0, PMP_LOCK_PAGE
    li t1, 0xdeadbeefcafebabe
    sd t1, 0(t0)

    /* Entry 0: NAPOT 8-byte allow RW at PMP_DENY_PAGE (+0..+7) -> overrides entry 30!
       NAPOT 8 bytes: (addr >> 2) | 0 */
    li t0, PMP_DENY_PAGE
    srli t0, t0, 2
    csrw 0x3b0, t0                 /* pmpaddr0 */
    li t0, 0x1b                    /* A=NAPOT(3), X=0, W=1, R=1 */
    csrw 0x3a0, t0                 /* pmpcfg0 byte 0 */

    /* Entry 30 (pmpaddr30=0x3ce, pmpcfg6=0x3a6 byte 6): NAPOT 4 KiB DENY at PMP_DENY_PAGE
       4 KiB NAPOT: (base >> 2) | 0x1ff */
    li t0, PMP_DENY_PAGE
    srli t0, t0, 2
    ori t0, t0, 0x1ff
    csrw 0x3ce, t0                 /* pmpaddr30 */

    /* Entry 31 (pmpaddr31=0x3cf, pmpcfg6=0x3a6 byte 7): NAPOT all-memory allow RWX
       All 56-bit PA NAPOT: -1 */
    li t0, -1
    csrw 0x3cf, t0                 /* pmpaddr31 */

    /* Write pmpcfg6 (0x3a6): byte 6 (entry 30) = 0x18 (NAPOT, RWX=0), byte 7 (entry 31) = 0x1f (NAPOT, RWX=7) */
    li t0, (0x1f << 56) | (0x18 << 48)
    csrw 0x3a6, t0
    csrr t1, 0x3a6
    bne t0, t1, 1f
    j 2f
1:  FAIL 0x101
2:
    /* Verify pmpaddr30/31 readback */
    csrr t1, 0x3ce
    li t0, PMP_DENY_PAGE
    srli t0, t0, 2
    ori t0, t0, 0x1ff
    bne t0, t1, 3f
    j 4f
3:  FAIL 0x102
4:
    /* Drop to S-mode to test 32-entry PMP priority (entry 0 > entry 30 > entry 31) */
    li t0, 0x1800
    csrc mstatus, t0
    li t0, 0x0800                  /* MPP = S (1) */
    csrs mstatus, t0
    la t0, s_pmp_test
    csrw mepc, t0
    mret

s_pmp_test:
    /* 1a. Entry 0 (8-byte allow) MUST override entry 30 (4 KiB deny) */
    li t0, PMP_DENY_PAGE
    li s0, 0                       /* clear expected trap cause */
    ld t1, 0(t0)
    bnez s0, s_pmp_fail1
    li t2, 0x1122334455667788
    bne t1, t2, s_pmp_fail1

    /* 1b. Offset +64 inside PMP_DENY_PAGE hits entry 30 (deny) -> load fault (cause=5) */
    li s0, 0
    li s1, 1                       /* tell M-trap to skip faulting insn */
    ld t1, 64(t0)
    li t2, 5
    bne s0, t2, s_pmp_fail2

    /* 1c. Store at +64 hits entry 30 -> store fault (cause=7) */
    li s0, 0
    li s1, 1
    sd t1, 64(t0)
    li t2, 7
    bne s0, t2, s_pmp_fail3

    /* 1d. RAM outside entry 30 hits entry 31 (allow RWX) -> succeeds */
    li t0, SCRATCH_AMO
    li s0, 0
    li t1, 0x5a5a5a5a
    sd t1, 0(t0)
    ld t2, 0(t0)
    bnez s0, s_pmp_fail4
    bne t1, t2, s_pmp_fail4

    /* Return to M-mode via ecall (a7 = 1) */
    li a7, 1
    ecall

s_pmp_fail1: FAIL 0x111
s_pmp_fail2: FAIL 0x112
s_pmp_fail3: FAIL 0x113
s_pmp_fail4: FAIL 0x114

m_after_pmp_s:
    /* 1e. Test entry 29 TOR lock + predecessor entry 28 lock!
       pmpaddr28 = PMP_LOCK_PAGE >> 2, pmpaddr29 = (PMP_LOCK_PAGE + 4096) >> 2
       pmpcfg6 byte 5 (entry 29) = 0x88 (L=1, A=TOR=1, RWX=0) */
    li t0, PMP_LOCK_PAGE
    srli t0, t0, 2
    csrw 0x3cc, t0                 /* pmpaddr28 */
    li t1, PMP_LOCK_PAGE + 4096
    srli t1, t1, 2
    csrw 0x3cd, t1                 /* pmpaddr29 */
    li t2, (0x1f << 56) | (0x18 << 48) | (0x88 << 40)
    csrw 0x3a6, t2                 /* lock entry 29 */

    /* Attempt to overwrite locked pmpaddr29 and TOR-predecessor pmpaddr28 -> must be ignored */
    li t3, 0x123456
    csrw 0x3cd, t3
    csrw 0x3cc, t3
    csrr t4, 0x3cd
    bne t4, t1, 5f
    csrr t4, 0x3cc
    bne t4, t0, 5f
    j 6f
5:  FAIL 0x115
6:
    /* Attempt to overwrite locked pmpcfg6 byte 5 -> must remain 0x88 */
    li t3, (0x1f << 56) | (0x18 << 48) | (0x00 << 40)
    csrw 0x3a6, t3
    csrr t4, 0x3a6
    bne t4, t2, 7f
    j 8f
7:  FAIL 0x116
8:
    /* Even in M-mode, locked entry 29 MUST deny load from PMP_LOCK_PAGE (cause=5)! */
    li t0, PMP_LOCK_PAGE
    li s0, 0
    li s1, 1
    ld t1, 0(t0)
    li t2, 5
    bne s0, t2, 9f
    j 10f
9:  FAIL 0x117
10:
    /* Log PMP32 pass */
    li t0, 1
    LOG_METRIC 100, t0

    /* =====================================================================
     * SECTION 2: BUILD Sv39 PAGE TABLES FOR 9-BIT ASID A (0x155) & B (0x055)
     * ===================================================================== */
    /* Zero page-table region [PT_ROOT_A .. PT_ROOT_A + 0x8000) */
    li t0, PT_ROOT_A
    li t1, PT_ROOT_A + 0x8000
11:
    sd zero, 0(t0)
    addi t0, t0, 8
    blt t0, t1, 11b

    /* Populate data pages with unique signatures */
    li t0, 0
    li t1, 16
    li t2, PA_POOL_A
    li t3, PA_POOL_B
12:
    li t4, 0xA000
    add t4, t4, t0
    sd t4, 0(t2)
    li t4, 0xB000
    add t4, t4, t0
    sd t4, 0(t3)
    ADD4K t2
    ADD4K t3
    addi t0, t0, 1
    blt t0, t1, 12b

    li t0, PA_GLOB_1;    li t1, 0x610b0001; sd t1, 0(t0)
    li t0, PA_GLOB_2;    li t1, 0x610b0002; sd t1, 0(t0)
    li t0, PA_REMAP_NEW; li t1, 0x0000c0de; sd t1, 0(t0)
    li t0, PA_RO_PAGE;   li t1, 0x524f5047; sd t1, 0(t0)
    li t0, PA_SUPER_2M;  li t1, 0x50200000; sd t1, 0(t0)
    li t0, PA_SUPER_2M + 0x10000; li t1, 0x50210000; sd t1, 0(t0)

    /* Seed 8 vector pages */
    li t0, 0
    li t1, 8
    li t2, PA_VEC_BASE
13:
    li t3, 0x7000
    add t3, t3, t0
    sd t3, 0(t2)
    sd t3, 8(t2)
    sd t3, 16(t2)
    sd t3, 24(t2)
    sd t3, 32(t2)
    sd t3, 40(t2)
    sd t3, 48(t2)
    sd t3, 56(t2)
    ADD4K t2
    addi t0, t0, 1
    blt t0, t1, 13b

    /* --- Root A (PT_ROOT_A) & Root B (PT_ROOT_B) ---
       VPN2=2 (0x80000000..0xbfffffff): 1 GiB identity leaf (RWXADG=0xff) for code/RAM!
       VPN2=0 (0x00000000..0x3fffffff): non-leaf pointer to PT_L1_A / PT_L1_B! */
    li t0, (RAM_BASE >> 12) << 10
    ori t0, t0, 0xff               /* V=1,R=1,W=1,X=1,U=0,G=1,A=1,D=1 -> 0xef! wait: U=0 so 0xef */
    andi t0, t0, ~0x10             /* clear U bit (keep S-mode accessible, G=1) */
    li t1, PT_ROOT_A
    sd t0, 16(t1)                  /* VPN2 = 2 -> offset 2*8 = 16 */
    li t1, PT_ROOT_B
    sd t0, 16(t1)

    /* Identity map MMIO at VPN2=0 -> NO, MMIO is at 0x10000000 (VPN2=0, VPN1=0x80)!
       Let's map MMIO 2 MiB leaf in L1 at VPN1=0x80 (offset 0x80*8 = 0x400) for both L1_A and L1_B! */
    li t0, (PT_L1_A >> 12) << 10
    ori t0, t0, 0x01               /* V=1 pointer */
    li t1, PT_ROOT_A
    sd t0, 0(t1)                   /* VPN2 = 0 */

    li t0, (PT_L1_B >> 12) << 10
    ori t0, t0, 0x01
    li t1, PT_ROOT_B
    sd t0, 0(t1)                   /* VPN2 = 0 */

    /* L1[0] -> PT_L0_A / PT_L0_B (covers VA 0x00000000..0x001fffff) */
    li t0, (PT_L0_A >> 12) << 10
    ori t0, t0, 0x01
    li t1, PT_L1_A
    sd t0, 0(t1)

    li t0, (PT_L0_B >> 12) << 10
    ori t0, t0, 0x01
    li t1, PT_L1_B
    sd t0, 0(t1)

    /* L1[1] -> 2 MiB superpage at VA_SUPER_2M (0x00200000) -> PA_SUPER_2M (RWAD=0xc7) */
    li t0, (PA_SUPER_2M >> 12) << 10
    ori t0, t0, 0xc7               /* V=1,R=1,W=1,A=1,D=1,G=0 */
    li t1, PT_L1_A
    sd t0, 8(t1)                   /* VPN1 = 1 -> offset 8 */

    /* L1[0x80] -> 2 MiB MMIO leaf at 0x10000000 (V,R,W,A,D,G = 0xe7) */
    li t0, (MMIO_BASE >> 12) << 10
    ori t0, t0, 0xe7
    li t1, PT_L1_A
    sd t0, 0x400(t1)
    li t1, PT_L1_B
    sd t0, 0x400(t1)

    /* L0_A[0x100..0x10f] -> PA_POOL_A (non-global, V,R,W,A,D = 0xc7)
       L0_B[0x100..0x10f] -> PA_POOL_B (non-global, V,R,W,A,D = 0xc7) */
    li t0, 0
    li t1, 16
    li t2, PT_L0_A + (0x100 * 8)
    li t3, PT_L0_B + (0x100 * 8)
    li t4, PA_POOL_A
    li t5, PA_POOL_B
14:
    srli a0, t4, 12
    slli a0, a0, 10
    ori a0, a0, 0xc7
    sd a0, 0(t2)
    srli a0, t5, 12
    slli a0, a0, 10
    ori a0, a0, 0xc7
    sd a0, 0(t3)
    addi t2, t2, 8
    addi t3, t3, 8
    ADD4K t4
    ADD4K t5
    addi t0, t0, 1
    blt t0, t1, 14b

    /* L0_A[0x120] & L0_B[0x120] -> PA_GLOB_1 (GLOBAL G=1: V,R,W,G,A,D = 0xe7) */
    li t0, (PA_GLOB_1 >> 12) << 10
    ori t0, t0, 0xe7
    li t1, PT_L0_A + (0x120 * 8)
    sd t0, 0(t1)
    li t1, PT_L0_B + (0x120 * 8)
    sd t0, 0(t1)

    /* L0_A[0x121] -> PA_RO_PAGE (READ-ONLY: V,R,A = 0x43, W=0, D=0) */
    li t0, (PA_RO_PAGE >> 12) << 10
    ori t0, t0, 0x43
    li t1, PT_L0_A + (0x121 * 8)
    sd t0, 0(t1)

    /* L0_A[0x130..0x137] -> PA_VEC_BASE (8 vector pages, V,R,W,A,D = 0xc7)
       L0_B[0x130]        -> PA_POOL_B   (different page for ASID switch VTLB test!) */
    li t0, 0
    li t1, 8
    li t2, PT_L0_A + (0x130 * 8)
    li t3, PA_VEC_BASE
15:
    srli a0, t3, 12
    slli a0, a0, 10
    ori a0, a0, 0xc7
    sd a0, 0(t2)
    addi t2, t2, 8
    ADD4K t3
    addi t0, t0, 1
    blt t0, t1, 15b

    li t0, (PA_POOL_B >> 12) << 10
    ori t0, t0, 0xc7
    li t1, PT_L0_B + (0x130 * 8)
    sd t0, 0(t1)

    /* L0_A[0x140..0x149] -> PA_THRASH_BASE (10 scalar thrash pages, V,R,W,A,D = 0xc7) */
    li t0, 0
    li t1, 10
    li t2, PT_L0_A + (0x140 * 8)
    li t3, PA_THRASH_BASE
16:
    srli a0, t3, 12
    slli a0, a0, 10
    ori a0, a0, 0xc7
    sd a0, 0(t2)
    addi t2, t2, 8
    ADD4K t3
    addi t0, t0, 1
    blt t0, t1, 16b

    /* Program all 17 HPM event selectors (events 1..17 on mhpmevent3..19) */
    /* First verify WARL rejection on mhpmevent3: selector 18 and 0x100 must clamp to 0 */
    li t0, 18
    csrw 0x323, t0
    csrr t1, 0x323
    bnez t1, warl_fail
    li t0, 0x100
    csrw 0x323, t0
    csrr t1, 0x323
    bnez t1, warl_fail
    j warl_ok
warl_fail:
    FAIL 0x200
warl_ok:
    /* Set mhpmevent3..19 = 1..17 (all modes enabled) */
    li t0,  1; csrw 0x323, t0      /* mhpmcounter3  = cycles */
    li t0,  2; csrw 0x324, t0      /* mhpmcounter4  = instret */
    li t0,  3; csrw 0x325, t0      /* mhpmcounter5  = branches */
    li t0,  4; csrw 0x326, t0      /* mhpmcounter6  = branch mispredicts */
    li t0,  5; csrw 0x327, t0      /* mhpmcounter7  = jumps */
    li t0,  6; csrw 0x328, t0      /* mhpmcounter8  = loads */
    li t0,  7; csrw 0x329, t0      /* mhpmcounter9  = stores */
    li t0,  8; csrw 0x32a, t0      /* mhpmcounter10 = atomics */
    li t0,  9; csrw 0x32b, t0      /* mhpmcounter11 = vector ops */
    li t0, 10; csrw 0x32c, t0      /* mhpmcounter12 = I$ misses */
    li t0, 11; csrw 0x32d, t0      /* mhpmcounter13 = D$ misses */
    li t0, 12; csrw 0x32e, t0      /* mhpmcounter14 = ITLB misses */
    li t0, 13; csrw 0x32f, t0      /* mhpmcounter15 = DTLB misses */
    li t0, 14; csrw 0x330, t0      /* mhpmcounter16 = STLB misses */
    li t0, 15; csrw 0x331, t0      /* mhpmcounter17 = pipeline stalls */
    li t0, 16; csrw 0x332, t0      /* mhpmcounter18 = exceptions */
    li t0, 17; csrw 0x333, t0      /* mhpmcounter19 = interrupts */

    /* Zero mhpmcounter3..19 */
    csrw 0xb03, zero; csrw 0xb04, zero; csrw 0xb05, zero; csrw 0xb06, zero
    csrw 0xb07, zero; csrw 0xb08, zero; csrw 0xb09, zero; csrw 0xb0a, zero
    csrw 0xb0b, zero; csrw 0xb0c, zero; csrw 0xb0d, zero; csrw 0xb0e, zero
    csrw 0xb0f, zero; csrw 0xb10, zero; csrw 0xb11, zero; csrw 0xb12, zero
    csrw 0xb13, zero
    csrw mcountinhibit, zero

    /* Build satp values: Sv39 (mode=8) | (ASID << 44) | (PPN) */
    li s8, (8 << 60) | (ASID_A << 44) | (PT_ROOT_A >> 12)
    li s9, (8 << 60) | (ASID_B << 44) | (PT_ROOT_B >> 12)

    /* Verify 9-bit ASID write/readback on satp */
    csrw satp, s8
    sfence.vma
    csrr t0, satp
    bne t0, s8, asid_satp_fail
    j asid_satp_ok
asid_satp_fail:
    FAIL 0x201
asid_satp_ok:

    /* Enter S-mode for STLB, 9-bit ASID, VTLB, and HPM workload tests */
    li t0, 0x1800
    csrc mstatus, t0
    li t0, 0x0800
    csrs mstatus, t0
    la t0, s_mmu_vtlb_test
    csrw mepc, t0
    mret

s_mmu_vtlb_test:
    /* =====================================================================
     * SECTION 2: L2 STLB (32-ENTRY) + 9-BIT ASID + SFENCE.VMA + SVINVAL
     * ===================================================================== */
    /* Pass 1 (ASID A = 0x155): touch 16 distinct 4 KiB pages (exceeds 8-entry L1 DTLB!) */
    li t0, 0
    li t1, 16
    li t2, VA_POOL
20:
    ld t3, 0(t2)
    li t4, 0xA000
    add t4, t4, t0
    bne t3, t4, stlb_fail1
    ADD4K t2
    addi t0, t0, 1
    blt t0, t1, 20b

    /* Also touch Global page VA_GLOB and 2 MiB superpage VA_SUPER_2M */
    li t0, VA_GLOB
    ld t1, 0(t0)
    li t2, 0x610b0001
    bne t1, t2, stlb_fail1
    li t0, VA_SUPER_2M
    ld t1, 0(t0)
    li t2, 0x50200000
    bne t1, t2, stlb_fail1
    li t0, VA_SUPER_2M + 0x10000
    ld t1, 0(t0)
    li t2, 0x50210000
    bne t1, t2, stlb_fail1

    /* Pass 2 (ASID A = 0x155): re-read all 16 pages!
       L1 DTLB (8 entries) MUST miss, L2 STLB (32 entries) MUST hit -> 0 STLB misses! */
    csrr s2, 0xc0f                 /* hpmcounter15 = dTlbMiss before */
    csrr s3, 0xc10                 /* hpmcounter16 = sTlbMiss before */
    li t0, 0
    li t1, 16
    li t2, VA_POOL
21:
    ld t3, 0(t2)
    li t4, 0xA000
    add t4, t4, t0
    bne t3, t4, stlb_fail2
    ADD4K t2
    addi t0, t0, 1
    blt t0, t1, 21b
    csrr t5, 0xc0f                 /* dTlbMiss after */
    csrr t6, 0xc10                 /* sTlbMiss after */
    sub t5, t5, s2                 /* delta dTlbMiss */
    sub t6, t6, s3                 /* delta sTlbMiss */
    LOG_METRIC 201, t5             /* stlb_pass2_dtlb_miss */
    LOG_METRIC 202, t6             /* stlb_pass2_stlb_miss */
    beqz t5, stlb_fail2            /* MUST have L1 DTLB misses (16 > 8) */
    bnez t6, stlb_fail2            /* MUST have 0 L2 STLB misses! */

    /* Switch satp to ASID B = 0x055 (NO sfence.vma! Same low 4 bits 0x5, bit 8 differs!) */
    csrw satp, s9
    li t0, 0
    li t1, 16
    li t2, VA_POOL
22:
    ld t3, 0(t2)
    li t4, 0xB000
    add t4, t4, t0
    bne t3, t4, stlb_fail3         /* 9-bit ASID differentiation! */
    ADD4K t2
    addi t0, t0, 1
    blt t0, t1, 22b

    /* Switch satp BACK to ASID A = 0x155 (NO sfence.vma!):
       Touch pages 6..15 of ASID A (guaranteed untouched by round-robin wrap) */
    csrw satp, s8
    csrr s3, 0xc10                 /* sTlbMiss before */
    li t0, 6
    li t1, 16
    li t2, VA_POOL + 6*4096
23:
    ld t3, 0(t2)
    li t4, 0xA000
    add t4, t4, t0
    bne t3, t4, stlb_fail4
    ADD4K t2
    addi t0, t0, 1
    blt t0, t1, 23b
    csrr t6, 0xc10
    sub t6, t6, s3
    LOG_METRIC 203, t6             /* asid_return_stlb_miss */
    bnez t6, stlb_fail4            /* MUST retain ASID A entries across satp switch! */

    /* Test ASID-targeted sfence.vma (x0, ASID_A) + Global bit preservation:
       Remap VA_POOL[0] in PT_L0_A -> PA_REMAP_NEW (0xc0de)
       Remap VA_GLOB in PT_L0_A    -> PA_GLOB_2 (0x610b0002) */
    li t0, (PA_REMAP_NEW >> 12) << 10
    ori t0, t0, 0xc7
    li t1, PT_L0_A + (0x100 * 8)
    sd t0, 0(t1)
    li t0, (PA_GLOB_2 >> 12) << 10
    ori t0, t0, 0xe7
    li t1, PT_L0_A + (0x120 * 8)
    sd t0, 0(t1)
    fence rw, rw

    /* Warm VA_GLOB in L1/STLB before ASID-only sfence */
    li t0, VA_GLOB
    ld t1, 0(t0)
    li t2, 0x610b0001
    bne t1, t2, stlb_fail5

    /* sfence.vma zero, ASID_A -> flushes ASID_A non-global, preserves G=1 & ASID_B! */
    li t0, ASID_A
    sfence.vma zero, t0

    /* VA_POOL[0] in ASID_A MUST now see 0xc0de */
    li t0, VA_POOL
    ld t1, 0(t0)
    li t2, 0x0000c0de
    bne t1, t2, stlb_fail5

    /* VA_GLOB MUST still see PA_GLOB_1 (G=1 preserved by ASID-targeted sfence!) */
    li t0, VA_GLOB
    ld t1, 0(t0)
    li t2, 0x610b0001
    bne t1, t2, stlb_fail6

    /* Full sfence.vma MUST flush G=1 -> VA_GLOB now sees PA_GLOB_2 */
    sfence.vma
    li t0, VA_GLOB
    ld t1, 0(t0)
    li t2, 0x610b0002
    bne t1, t2, stlb_fail6

    /* Test Svinval (sinval.vma + sfence.w.inval + sfence.inval.ir) */
    li t0, (PA_POOL_A >> 12) << 10
    ori t0, t0, 0xc7
    li t1, PT_L0_A + (0x100 * 8)
    sd t0, 0(t1)
    fence rw, rw
    sfence.w.inval
    li t0, VA_POOL
    li t1, ASID_A
    sinval.vma t0, t1
    sfence.inval.ir
    li t0, VA_POOL
    ld t1, 0(t0)
    li t2, 0xA000
    bne t1, t2, stlb_fail7

    j vtlb_test_start

stlb_fail1: FAIL 0x211
stlb_fail2: FAIL 0x212
stlb_fail3: FAIL 0x213
stlb_fail4: FAIL 0x214
stlb_fail5: FAIL 0x215
stlb_fail6: FAIL 0x216
stlb_fail7: FAIL 0x217

    /* =====================================================================
     * SECTION 3: PERSISTENT 8-ENTRY VTLB + PTE-READ REDUCTION (>= 80%)
     * ===================================================================== */
vtlb_test_start:
    vsetivli t0, 8, e64, m1, ta, ma

    /* --- Pass A (Baseline: sfence.vma + cbo.flush PTEs every iteration) --- */
    li t0, MMIO_PTE_RESET
    sd zero, 0(t0)
    csrr s2, 0xc10                 /* sTlbMiss before Pass A */
    li t0, 0
    li t1, 16
30:
    sfence.vma
    li t2, PT_L0_A + (0x130 * 8)
    cbo.flush 0(t2)
    li t2, VA_VEC
    vle64.v v1, (t2);  vse64.v v1, (t2)
    ADD4K t2
    vle64.v v2, (t2);  vse64.v v2, (t2)
    ADD4K t2
    vle64.v v3, (t2);  vse64.v v3, (t2)
    ADD4K t2
    vle64.v v4, (t2);  vse64.v v4, (t2)
    addi t0, t0, 1
    blt t0, t1, 30b
    csrr t6, 0xc10
    sub s4, t6, s2                 /* s4 = Pass A sTlbMiss */
    li t0, MMIO_PTE_READ
    ld s5, 0(t0)                   /* s5 = Pass A AXI PTE reads */
    LOG_METRIC 301, s4             /* vtlb_passA_stlb_miss */
    LOG_METRIC 302, s5             /* vtlb_passA_axi_pte_reads */

    /* --- Pass B (Persistent VTLB: single cold start, 16 iterations NO sfence.vma) --- */
    sfence.vma
    li t2, PT_L0_A + (0x130 * 8)
    cbo.flush 0(t2)
    li t0, MMIO_PTE_RESET
    sd zero, 0(t0)
    csrr s2, 0xc0f                 /* dTlbMiss before Pass B */
    csrr s3, 0xc10                 /* sTlbMiss before Pass B */
    li t0, 0
    li t1, 16
31:
    li t2, VA_VEC
    vle64.v v1, (t2);  vse64.v v1, (t2)
    ADD4K t2
    vle64.v v2, (t2);  vse64.v v2, (t2)
    ADD4K t2
    vle64.v v3, (t2);  vse64.v v3, (t2)
    ADD4K t2
    vle64.v v4, (t2);  vse64.v v4, (t2)
    addi t0, t0, 1
    blt t0, t1, 31b
    csrr t5, 0xc0f
    csrr t6, 0xc10
    sub t5, t5, s2                 /* Pass B dTlbMiss */
    sub s6, t6, s3                 /* s6 = Pass B sTlbMiss */
    li t0, MMIO_PTE_READ
    ld s7, 0(t0)                   /* s7 = Pass B AXI PTE reads */
    LOG_METRIC 303, t5             /* vtlb_passB_dtlb_miss */
    LOG_METRIC 304, s6             /* vtlb_passB_stlb_miss */
    LOG_METRIC 305, s7             /* vtlb_passB_axi_pte_reads */

    /* Verify >= 80% reduction: 5 * PassB <= PassA (both STLB misses and AXI PTE reads!) */
    beqz s4, vtlb_fail1
    beqz s5, vtlb_fail1
    li t0, 5
    mul t1, s6, t0
    bgtu t1, s4, vtlb_fail1
    mul t1, s7, t0
    bgtu t1, s5, vtlb_fail1

    /* --- Pass C: Prove ALL 8 VTLB slots persist EVEN WHEN scalar L1 DTLB is thrashed! --- */
    /* Warm all 8 vector pages in VTLB */
    li t0, 0
    li t1, 8
    li t2, VA_VEC
32:
    vle64.v v1, (t2)
    ADD4K t2
    addi t0, t0, 1
    blt t0, t1, 32b
    /* Thrash scalar 8-entry L1 DTLB with 10 other pages */
    li t0, 0
    li t1, 10
    li t2, VA_THRASH
33:
    ld t3, 0(t2)
    ADD4K t2
    addi t0, t0, 1
    blt t0, t1, 33b
    /* Re-load all 8 vector pages -> MUST hit persistent 8-entry VTLB (0 dTlbMiss!) */
    csrr s2, 0xc0f
    li t0, 0
    li t1, 8
    li t2, VA_VEC
34:
    vle64.v v1, (t2)
    vmv.x.s t3, v1
    li t4, 0x7000
    add t4, t4, t0
    bne t3, t4, vtlb_fail2
    ADD4K t2
    addi t0, t0, 1
    blt t0, t1, 34b
    csrr t5, 0xc0f
    sub t5, t5, s2
    LOG_METRIC 306, t5             /* vtlb_8entry_after_thrash_dtlb_miss */
    bnez t5, vtlb_fail2

    /* --- VTLB Flush & Permission Safety Tests --- */
    /* 3a. Read-only page: vle64.v fills VTLB (writePerm=0), then vse64.v MUST trap cause=15! */
    li t0, VA_RO
    vle64.v v1, (t0)
    vmv.x.s t1, v1
    li t2, 0x524f5047
    bne t1, t2, vtlb_fail3
    li s0, 0
    li s1, 1
    vse64.v v1, (t0)
    li t2, 15                      /* Store/AMO page fault */
    bne s0, t2, vtlb_fail3

    /* 3b. Remap VA_VEC[0] -> PA_REMAP_NEW + sfence.vma -> vle64.v MUST see 0xc0de! */
    li t0, (PA_REMAP_NEW >> 12) << 10
    ori t0, t0, 0xc7
    li t1, PT_L0_A + (0x130 * 8)
    sd t0, 0(t1)
    fence rw, rw
    sfence.vma
    li t0, VA_VEC
    vle64.v v1, (t0)
    vmv.x.s t1, v1
    li t2, 0x0000c0de
    bne t1, t2, vtlb_fail4

    /* 3c. satp ASID switch (ASID A -> ASID B) -> VTLB flushed, vle64.v VA_VEC[0] MUST see 0xB000! */
    csrw satp, s9
    li t0, VA_VEC
    vle64.v v1, (t0)
    vmv.x.s t1, v1
    li t2, 0xB000
    bne t1, t2, vtlb_fail5

    /* Switch back to ASID A for HPM tests */
    csrw satp, s8
    j hpm_workload

vtlb_fail1: FAIL 0x301
vtlb_fail2: FAIL 0x302
vtlb_fail3: FAIL 0x303
vtlb_fail4: FAIL 0x304
vtlb_fail5: FAIL 0x305

    /* =====================================================================
     * SECTION 4: MICROARCHITECTURE HPM EVENTS (1..17) + SSCOFPMF FILTERING/OVF
     * ===================================================================== */
hpm_workload:
    /* Exercise remaining events deterministically:
       - Branch mispredicts (alternating taken/not-taken loop)
       - Jumps (jal + jalr)
       - AMOs (amoadd.d + lr.d / sc.d)
       - Pipeline stalls (dependent div chain)
       - Vector ops (vadd.vv) */
    li t0, 0
    li t1, 24
    li t2, 0
40:
    andi t3, t0, 1
    bnez t3, 41f
    addi t2, t2, 1
    j 42f
41:
    addi t2, t2, 2
42:
    addi t0, t0, 1
    blt t0, t1, 40b

    /* Explicit JAL + JALR calls */
    jal ra, hpm_jump_target
    la t0, hpm_jump_target
    jalr ra, t0, 0

    /* AMOs & LR/SC */
    li t0, SCRATCH_AMO
    sd zero, 0(t0)
    li t1, 7
    amoadd.d t2, t1, (t0)
    amoadd.d t2, t1, (t0)
    lr.d t2, (t0)
    addi t2, t2, 1
    sc.d t3, t2, (t0)

    /* Dependent DIV chain to guarantee pipeline stalls */
    li t0, 1000003
    li t1, 7
    div t0, t0, t1
    div t0, t0, t1
    div t0, t0, t1
    div t0, t0, t1

    /* Vector arithmetic */
    vadd.vv v5, v1, v2

    /* Jump to a cold I-cache line & cold ITLB page? Already in Sv39 RAM so I$ & ITLB misses happened on entry! */
    /* Trigger an exception (ecall a7=2) to return to M-mode and trigger Sscofpmf overflow test */
    li a7, 2
    ecall

hpm_jump_target:
    ret

m_hpm_sscofpmf:
    /* First log all 17 counters accumulated so far (events 1..16 already non-zero; event 17 tested next) */
    /* Test Sscofpmf MINH filtering + counter overflow interrupt (cause = 0x800000000000000d) on mhpmcounter3!
       Save current mhpmcounter3 (event 1 = cycles) first */
    csrr s10, 0xb03
    LOG_METRIC 1, s10

    /* Configure mhpmevent3: MINH=1 (bit 62), selector=1 (cycles), OF=0 */
    li t0, (1 << 62) | 1
    csrw 0x323, t0
    li t0, 100
    csrw 0xb03, t0
    /* Spin 16 iterations in M-mode: mhpmcounter3 MUST stay == 100 because MINH=1! */
    li t1, 16
45:
    addi t1, t1, -1
    bnez t1, 45b
    csrr t2, 0xb03
    li t0, 100
    bne t2, t0, hpm_fail_minh

    /* Now arm mhpmcounter3 = -8, enable LCOFIE (mie bit 13) + MIE (mstatus bit 3), drop to S-mode! */
    li t0, -8
    csrw 0xb03, t0
    li t0, (1 << 13)
    csrw mie, t0
    li s11, 0                      /* overflow IRQ flag */
    li t0, 0x1800
    csrc mstatus, t0
    li t0, 0x0880                  /* MPP = S (1), MPIE = 1 */
    csrs mstatus, t0
    la t0, s_ovf_wait
    csrw mepc, t0
    mret

s_ovf_wait:
    /* Wait briefly in S-mode until LCOF interrupt fires (handled in M-mode) */
    li t0, 64
46:
    addi t0, t0, -1
    bnez t0, 46b
    li a7, 3
    ecall

hpm_fail_minh:
    FAIL 0x401

m_hpm_final:
    /* Verify overflow interrupt occurred! */
    beqz s11, hpm_fail_ovf
    /* Verify OF bit (bit 63) is set in mhpmevent3 AND bit 3 is set in scountovf (0xda0) */
    csrr t0, 0x323
    bgez t0, hpm_fail_ovf          /* bit 63 must be 1 (negative signed 64-bit) */
    csrr t0, 0xda0
    andi t0, t0, 8
    beqz t0, hpm_fail_ovf

    /* Inhibit all counters before logging snapshot */
    li t0, 0xfffff
    csrw mcountinhibit, t0

    /* Log events 2..17 (event 1 already logged as tag 1) */
    csrr t0, 0xb04; LOG_METRIC  2, t0
    csrr t0, 0xb05; LOG_METRIC  3, t0
    csrr t0, 0xb06; LOG_METRIC  4, t0
    csrr t0, 0xb07; LOG_METRIC  5, t0
    csrr t0, 0xb08; LOG_METRIC  6, t0
    csrr t0, 0xb09; LOG_METRIC  7, t0
    csrr t0, 0xb0a; LOG_METRIC  8, t0
    csrr t0, 0xb0b; LOG_METRIC  9, t0
    csrr t0, 0xb0c; LOG_METRIC 10, t0
    csrr t0, 0xb0d; LOG_METRIC 11, t0
    csrr t0, 0xb0e; LOG_METRIC 12, t0
    csrr t0, 0xb0f; LOG_METRIC 13, t0
    csrr t0, 0xb10; LOG_METRIC 14, t0
    csrr t0, 0xb11; LOG_METRIC 15, t0
    csrr t0, 0xb12; LOG_METRIC 16, t0
    csrr t0, 0xb13; LOG_METRIC 17, t0

    /* Verify every single event 1..17 is non-zero! */
    beqz s10, hpm_fail_zero
    csrr t0, 0xb04; beqz t0, hpm_fail_zero
    csrr t0, 0xb05; beqz t0, hpm_fail_zero
    csrr t0, 0xb06; beqz t0, hpm_fail_zero
    csrr t0, 0xb07; beqz t0, hpm_fail_zero
    csrr t0, 0xb08; beqz t0, hpm_fail_zero
    csrr t0, 0xb09; beqz t0, hpm_fail_zero
    csrr t0, 0xb0a; beqz t0, hpm_fail_zero
    csrr t0, 0xb0b; beqz t0, hpm_fail_zero
    csrr t0, 0xb0c; beqz t0, hpm_fail_zero
    csrr t0, 0xb0d; beqz t0, hpm_fail_zero
    csrr t0, 0xb0e; beqz t0, hpm_fail_zero
    csrr t0, 0xb0f; beqz t0, hpm_fail_zero
    csrr t0, 0xb10; beqz t0, hpm_fail_zero
    csrr t0, 0xb11; beqz t0, hpm_fail_zero
    csrr t0, 0xb12; beqz t0, hpm_fail_zero
    csrr t0, 0xb13; beqz t0, hpm_fail_zero

    /* PASS! */
    li t0, MMIO_EXIT
    li t1, 1
    sd t1, 0(t0)
done_spin:
    j done_spin

hpm_fail_ovf:
    FAIL 0x402
hpm_fail_zero:
    FAIL 0x403

fail_exit:
    slli t0, t0, 1
    ori t0, t0, 1                  /* odd > 1 = failure code */
    li t1, MMIO_EXIT
    sd t0, 0(t1)
    j done_spin

/* =====================================================================
 * M-MODE TRAP HANDLER
 * ===================================================================== */
.balign 4
m_trap_handler:
    csrr t0, mcause
    /* Check LCOF interrupt (0x800000000000000d) */
    li t1, (1 << 63) | 13
    beq t0, t1, m_handle_lcof
    /* Check S-mode ecall (cause = 9) */
    li t1, 9
    beq t0, t1, m_handle_ecall
    /* Expected fault skip? (s1 == 1) */
    beqz s1, m_unexpected_trap
    mv s0, t0                      /* record mcause in s0 */
    li s1, 0
    csrr t1, mepc
    /* Check instruction length (compressed vs 32-bit) using lowest 2 bits */
    lhu t2, 0(t1)
    andi t2, t2, 3
    li t3, 3
    beq t2, t3, 1f
    addi t1, t1, 2
    j 2f
1:
    addi t1, t1, 4
2:
    csrw mepc, t1
    mret

m_handle_lcof:
    li s11, 1
    li t0, (1 << 13)
    csrc mip, t0
    csrc mie, t0
    mret

m_handle_ecall:
    li t1, 1
    beq a7, t1, m_after_pmp_s
    li t1, 2
    beq a7, t1, m_hpm_sscofpmf
    li t1, 3
    beq a7, t1, m_hpm_final
    FAIL 0x501

m_unexpected_trap:
    csrr t2, mepc
    LOG_METRIC 998, t2
    csrr t2, mtval
    LOG_METRIC 999, t2
    li t1, 0x8000
    or t0, t0, t1
    j fail_exit
"""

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


def elaborate_unit(cfg: dict[str, Any], top: str | None, out_dir: Path, formal_layers: bool) -> tuple[Path, float]:
    t0 = monotonic()
    out_dir.mkdir(parents=True, exist_ok=True)
    cfg_path = out_dir / "config.json"
    cfg_path.write_text(json.dumps(cfg, indent=2) + "\n")
    rtl_dir = out_dir / "rtl"
    cmd = ["build-ditdah-a1", "--no-trace", "--config", str(cfg_path), "--output", str(rtl_dir)]
    if top:
        cmd.extend(["--top", top])
    if formal_layers:
        cmd.append("--formal-layers")
    subprocess.run(cmd, check=True, cwd=ROOT, stdout=subprocess.DEVNULL)
    return rtl_dir, round(monotonic() - t0, 3)


def write_sby_file(
    rtl_dir: Path,
    tag: str,
    top: str,
    mode: str,
    depth: int,
    include_safety: bool,
    include_cover: bool,
    solver: str = "bitwuzla",
) -> None:
    rtl_files = [rtl_dir / l.strip() for l in (rtl_dir / "filelist.f").read_text().splitlines() if l.strip()]
    formal_dir = rtl_dir / "formal"
    selected: list[Path] = []
    seen: set[str] = set()
    if formal_dir.is_dir():
        for base_formal in sorted(formal_dir.glob("*_Formal.sv")):
            seen.add(base_formal.name)
            selected.append(base_formal)
    for fname, enabled in (("safety.f", include_safety), ("assume.f", True), ("cover.f", include_cover)):
        fpath = formal_dir / fname
        if enabled and fpath.is_file():
            for line in fpath.read_text().splitlines():
                name = line.strip()
                if name and name not in seen:
                    seen.add(name)
                    selected.append(formal_dir / name)

    included_layers: set[str] = set()
    for src in selected:
        if src.name.startswith("layers-"):
            for m in re.finditer(r'`include\s+"([^"]+)"', src.read_text()):
                included_layers.add(m.group(1))
    top_formal = [src for src in selected if src.name not in included_layers]
    extra_layer_headers = [src for src in selected if src.name in included_layers]
    header_files = sorted(formal_dir.glob("layers-*-Formal.sv")) if formal_dir.is_dir() else []

    reset_sv = rtl_dir / f"sync_reset_{tag}.sv"
    reset_sv.write_text(
        SYNC_RESET_SV
        + f"bind {top} ditdah_formal_sync_reset u_ditdah_formal_sync_reset (.clock(clock), .reset(reset));\n"
    )
    all_inputs = [*rtl_files, *top_formal, reset_sv]
    sby_files: list[Path] = []
    seen_p: set[str] = set()
    for p in [*all_inputs, *extra_layer_headers, *header_files]:
        rel = str(p.relative_to(rtl_dir))
        if rel not in seen_p:
            seen_p.add(rel)
            sby_files.append(p)

    slang_inputs = " ".join(p.name for p in all_inputs)
    script_lines = [
        "plugin -i slang",
        f"read_slang --single-unit --top {top} -I . {slang_inputs}",
        f"prep -top {top}",
    ]
    if mode in ("bmc", "prove") and not include_cover:
        script_lines.append("chformal -cover -remove")
    if mode == "cover":
        script_lines.append("chformal -assert -remove")

    file_list = "\n".join(str(p.relative_to(rtl_dir)) for p in sby_files)
    (rtl_dir / f"{tag}.sby").write_text(
        f"[options]\nmode {mode}\ndepth {depth}\nvcd off\n\n"
        f"[engines]\nsmtbmc {solver}\n\n"
        f"[script]\n" + "\n".join(script_lines) + "\n\n"
        f"[files]\n{file_list}\n"
    )


def build_remote_runner(
    remote_dir: str,
    gcc_module: str,
    rpath: str,
    mem_guard: str,
    run_sim: bool,
    run_formal: bool,
    run_yosys: bool,
    formal_tags: list[tuple[str, str]],
    depth_specs: list[tuple[str, str, int, int]],
) -> str:
    mg_prefix = f"python3 {shlex.quote(mem_guard)} --max-rss-gb 32 --min-avail-gb 64 --max-swap-gb 8 -- " if mem_guard else ""
    mod_line = f"source /etc/profile.d/modules.sh 2>/dev/null || true\nmodule load {shlex.quote(gcc_module)} 2>/dev/null || true\n" if gcc_module else ""
    rpath_flag = f'-LDFLAGS "-Wl,-rpath,{rpath}"' if rpath else ""
    lines = [
        "#!/usr/bin/env bash",
        "set -uo pipefail",
        f'trap "rm -rf {remote_dir}" EXIT',
        mod_line,
        f"cd {remote_dir}",
        "overall_rc=0",
        'echo "=== REMOTE ENVIRONMENT ==="',
        'echo "HOST=$(hostname) CPUS=$(nproc)"',
    ]
    if run_sim:
        lines.extend([
            'echo "=== COMPILE BAREMETAL RISCV TEST ==="',
            "if riscv64-unknown-elf-gcc -march=rv64imafdcv_zba_zbb_zbs_zicbom_zicboz_svinval -mabi=lp64d "
            "-nostdlib -nostartfiles -Ttext=0x80000000 -Wl,--no-warn-rwx-segments "
            "-o hpm_mmu_pmp_test.elf hpm_mmu_pmp_test.S && "
            "riscv64-unknown-elf-objcopy -O binary hpm_mmu_pmp_test.elf hpm_mmu_pmp_test.bin; then",
            '  echo "=== VERILATOR COMPILE ==="',
            f"  if {mg_prefix}verilator --cc --exe --build -j 32 --build-jobs 32 -Wno-fatal "
            '--x-assign fast --x-initial fast --noassert -O1 -CFLAGS -O1 -MAKEFLAGS "PYTHON3=python3" '
            "--output-split 20000 "
            f"{rpath_flag} "
            "-Isoc/rtl --top-module DitDahA1 --Mdir obj_soc "
            "$(sed 's|^|soc/rtl/|' soc/rtl/filelist.f) sim_main.cpp; then",
            '    echo "=== VERILATOR SIM ==="',
            f"    {mg_prefix}./obj_soc/VDitDahA1 hpm_mmu_pmp_test.bin 2000000 > sim_result.json || overall_rc=1",
            "    cat sim_result.json || true",
            "  else",
            "    overall_rc=1",
            "  fi",
            "else",
            "  overall_rc=1",
            "fi",
        ])
    if run_formal:
        lines.append('echo "=== SBY FORMAL PROOFS ==="')
        lines.append(
            'for _py in /usr/bin/python3.14 /usr/bin/python3.13 /usr/bin/python3.12 /usr/bin/python3.11; do '
            'if [ -x "$_py" ]; then mkdir -p _pybin && ln -sf "$_py" _pybin/python3 && export PATH="$PWD/_pybin:$PATH"; break; fi; done'
        )
        for unit_name, tag in formal_tags:
            lines.append(
                f'echo "--- SBY {tag} ---"\n'
                f'(cd formal/{unit_name} && {mg_prefix}sby -f {tag}.sby) || {{ overall_rc=1; tail -n 40 formal/{unit_name}/{tag}/model/design.log 2>/dev/null || true; }}'
            )
    if run_yosys:
        lines.append('echo "=== YOSYS LOGIC DEPTH ==="')
        for name, top, max_g, max_l in depth_specs:
            lines.append(
                f'echo "--- DEPTH {name} ({top}) ---"\n'
                f'sv_files="$(sed "s|^|depth/{name}/rtl/|" depth/{name}/rtl/filelist.f | tr "\\n" " ")"\n'
                f'{mg_prefix}yosys -p "'
                f"plugin -i slang; read_slang --top {top} $sv_files; "
                f"synth -top {top} -flatten -noabc; "
                f"abc -g AND,OR,XOR,NAND,NOR,XNOR,MUX; opt_clean; ltp -noff"
                f'" > depth_{name}_gates.log || overall_rc=1\n'
                f'{mg_prefix}yosys -p "'
                f"plugin -i slang; read_slang --top {top} $sv_files; "
                f"synth -top {top} -flatten -noabc; "
                f"abc -lut 6; opt_clean; ltp -noff"
                f'" > depth_{name}_lut6.log || overall_rc=1\n'
                f'grep -E "Longest topological path" depth_{name}_gates.log || true\n'
                f'grep -E "Longest topological path" depth_{name}_lut6.log || true'
            )
    lines.append('echo "=== ALL REMOTE CHECKS COMPLETE (rc=$overall_rc) ==="')
    lines.append('exit $overall_rc')
    return "\n".join(lines) + "\n"


def parse_ltp(text: str) -> int | None:
    m = re.search(r"Longest topological path.*?\(length=(\d+)\)", text)
    return int(m.group(1)) if m else None


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output", type=Path, default=Path("result/hpm-mmu-pmp"))
    parser.add_argument("--remote-host", default=os.environ.get("DITDAH_REMOTE_HOST", ""))
    parser.add_argument("--remote-dir", default=os.environ.get("DITDAH_REMOTE_DIR", ""))
    parser.add_argument("--gcc-module", default=os.environ.get("DITDAH_REMOTE_GCC_MODULE", ""))
    parser.add_argument("--rpath", default=os.environ.get("DITDAH_REMOTE_RPATH", ""))
    parser.add_argument("--mem-guard-local", default=os.environ.get("DITDAH_MEM_GUARD", ""))
    parser.add_argument("--skip-sim", action="store_true")
    parser.add_argument("--skip-formal", action="store_true")
    parser.add_argument("--skip-yosys", action="store_true")
    parser.add_argument("--reuse-rtl", action="store_true")
    parser.add_argument("--local", action="store_true")
    parser.add_argument("--solver", default="bitwuzla")
    args = parser.parse_args()

    if not args.local and (not args.remote_host or not args.remote_dir):
        print("Error: pass --local or --remote-host and --remote-dir (or DITDAH_REMOTE_HOST / DITDAH_REMOTE_DIR).", file=sys.stderr)
        return 2

    out_dir = args.output.resolve()
    stage = out_dir / "stage"
    if stage.exists() and not args.reuse_rtl:
        shutil.rmtree(stage)
    stage.mkdir(parents=True, exist_ok=True)
    t_total = monotonic()
    rtl_times: dict[str, float] = {}

    if not args.skip_sim:
        if not (args.reuse_rtl and (stage / "soc" / "rtl" / "filelist.f").is_file()):
            _, rtl_times["DitDahA1"] = elaborate_unit(full_soc_config(), None, stage / "soc", formal_layers=False)
        (stage / "sim_main.cpp").write_text(SIM_MAIN_CPP)
        (stage / "hpm_mmu_pmp_test.S").write_text(TEST_ASM)

    formal_tags: list[tuple[str, str]] = []
    if not args.skip_formal:
        for unit_name, top, cfg, tasks in formal_unit_configs():
            rtl_dir = stage / "formal" / unit_name / "rtl"
            if not (args.reuse_rtl and (rtl_dir / "filelist.f").is_file()):
                rtl_dir, rtl_times[f"formal_{unit_name}"] = elaborate_unit(cfg, top, stage / "formal" / unit_name, formal_layers=True)
            for tag, mode, depth, inc_safety, inc_cover in tasks:
                write_sby_file(rtl_dir, tag, top, mode, depth, inc_safety, inc_cover, solver=args.solver)
                formal_tags.append((f"{unit_name}/rtl", tag))

    depth_specs: list[tuple[str, str, int, int]] = []
    if not args.skip_yosys:
        for name, build_top, yosys_top, cfg, max_g, max_l in depth_unit_configs():
            if not (args.reuse_rtl and (stage / "depth" / name / "rtl" / "filelist.f").is_file()):
                _, rtl_times[f"depth_{name}"] = elaborate_unit(cfg, build_top, stage / "depth" / name, formal_layers=False)
            depth_specs.append((name, yosys_top, max_g, max_l))

    run_dir = str(stage) if args.local else args.remote_dir
    remote_mg = ""
    if not args.local and args.mem_guard_local and Path(args.mem_guard_local).is_file():
        shutil.copy2(args.mem_guard_local, stage / "mem_guard.py")
        remote_mg = f"{args.remote_dir}/mem_guard.py"

    runner_sh = stage / "run_remote.sh"
    runner_text = build_remote_runner(
        run_dir,
        "" if args.local else args.gcc_module,
        "" if args.local else args.rpath,
        remote_mg,
        not args.skip_sim,
        not args.skip_formal,
        not args.skip_yosys,
        formal_tags,
        depth_specs,
    )
    if args.local:
        runner_text = runner_text.replace(f'trap "rm -rf {run_dir}" EXIT\n', "")
    runner_sh.write_text(runner_text)
    runner_sh.chmod(0o755)

    t_remote = monotonic()
    if args.local:
        proc = subprocess.run(["bash", str(runner_sh)], capture_output=True, text=True)
    else:
        ssh_opts = ["-o", "BatchMode=yes", "-o", "ClearAllForwardings=yes"]
        subprocess.run(
            ["ssh", *ssh_opts, args.remote_host, f"mkdir -p {shlex.quote(args.remote_dir)}"],
            check=True,
        )
        subprocess.run(
            ["rsync", "-az", "--delete", "-e", "ssh -o BatchMode=yes -o ClearAllForwardings=yes", f"{stage}/", f"{args.remote_host}:{args.remote_dir}/"],
            check=True,
        )
        proc = subprocess.run(
            ["ssh", *ssh_opts, args.remote_host, f"bash {shlex.quote(args.remote_dir)}/run_remote.sh"],
            capture_output=True,
            text=True,
        )
    remote_seconds = round(monotonic() - t_remote, 3)
    log_path = out_dir / "remote.log"
    log_path.write_text(proc.stdout + "\n--- STDERR ---\n" + proc.stderr)
    print(proc.stdout)
    if proc.stderr:
        print(proc.stderr, file=sys.stderr)
    if proc.returncode != 0:
        print(f"Remote execution failed (rc={proc.returncode}); see {log_path}", file=sys.stderr)
        return proc.returncode

    report: dict[str, Any] = {
        "totalSeconds": round(monotonic() - t_total, 3),
        "remoteSeconds": remote_seconds,
        "rtlGenSeconds": rtl_times,
    }

    if not args.skip_sim:
        m = re.search(r'(\{"finished":.*?\})\s*$', proc.stdout, flags=re.MULTILINE)
        if not m:
            print("Missing simulation JSON output", file=sys.stderr)
            return 1
        sim = json.loads(m.group(1))
        report["simulation"] = sim
        metrics = {int(k): int(v) for k, v in sim["metrics"].items()}
        assert sim["finished"] and sim["exit_code"] == 1, sim
        assert metrics.get(100) == 1, "PMP32 checkpoint missing"
        assert metrics.get(201, 0) > 0 and metrics.get(202, -1) == 0, "STLB pass2 check failed"
        assert metrics.get(203, -1) == 0, "ASID return STLB retention failed"
        pass_a_stlb, pass_b_stlb = metrics[301], metrics[304]
        pass_a_axi, pass_b_axi = metrics[302], metrics[305]
        stlb_red = 100.0 * (1.0 - pass_b_stlb / max(1, pass_a_stlb))
        axi_red = 100.0 * (1.0 - pass_b_axi / max(1, pass_a_axi))
        assert stlb_red >= 80.0 and axi_red >= 80.0, (stlb_red, axi_red)
        assert metrics.get(306, -1) == 0, "8-entry VTLB thrash test failed"
        hpm_names = [
            "cycles", "instret", "branches", "branch_mispredicts", "jumps",
            "loads", "stores", "atomics", "vector_ops", "icache_miss",
            "dcache_miss", "itlb_miss", "dtlb_miss", "stlb_miss",
            "pipeline_stall", "exceptions", "interrupts",
        ]
        hpm_map = {hpm_names[i - 1]: metrics.get(i, 0) for i in range(1, 18)}
        for k, v in hpm_map.items():
            assert v > 0, f"HPM event {k} stayed zero!"
        report["vtlbReductionPct"] = {"stlbMisses": round(stlb_red, 2), "axiPteReads": round(axi_red, 2)}
        report["hpmEvents"] = hpm_map

    if not args.skip_yosys:
        depth_results: dict[str, Any] = {}
        for name, top, max_g, max_l in depth_specs:
            sec = re.search(rf"--- DEPTH {re.escape(name)} \({re.escape(top)}\) ---\n(.*?)(?=\n--- |\n=== |\Z)", proc.stdout, flags=re.DOTALL)
            assert sec, f"Missing Yosys depth output for {name}"
            ltps = [int(x) for x in re.findall(r"Longest topological path.*?\(length=(\d+)\)", sec.group(1))]
            assert len(ltps) == 2, f"Expected 2 LTP lines for {name}, got {ltps}"
            gates, lut6 = ltps[0], ltps[1]
            depth_results[name] = {"top": top, "gates": gates, "lut6": lut6, "maxGates": max_g, "maxLut6": max_l}
            assert gates <= max_g and lut6 <= max_l, f"{name} exceeded depth budget: gates={gates} (max {max_g}), lut6={lut6} (max {max_l})"
        report["logicDepth"] = depth_results

    summary_path = out_dir / "summary.json"
    summary_path.write_text(json.dumps(report, indent=2) + "\n")
    print(f"Summary written to {summary_path}")
    print(json.dumps(report, indent=2))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
