#!/usr/bin/env python3
# SPDX-FileCopyrightText: 2026 Huang Rui <vowstar@gmail.com>
# SPDX-License-Identifier: MIT
"""LSU Store Buffer, STLF, 4-way L1D, Write-Allocate, MSHR, 2-way L1I verification,
4-core RVWMO litmus tests, IPC benchmark, SBY formal proofs, and Yosys depth check.
"""

from __future__ import annotations

import argparse
import json
import os
import shlex
import shutil
import subprocess
import sys
from pathlib import Path
from time import monotonic

ROOT = Path(__file__).resolve().parent.parent


def _ram_and_device_regions() -> list[dict]:
    return [
        {
            "base": "0",
            "size": "16777216",
            "readable": True,
            "writable": True,
            "executable": True,
            "atomic": True,
            "device": False,
            "dataCacheable": True,
        },
        {
            "base": "33554432",
            "size": "65536",
            "readable": True,
            "writable": True,
            "executable": False,
            "atomic": False,
            "device": True,
            "dataCacheable": False,
        },
    ]


def single_config(*, enhanced: bool) -> dict:
    return {
        "hartCount": 1,
        "virtualAddressBits": 0,
        "pmpEntries": 0,
        "iCacheBytes": 8192,
        "iCacheWays": 2 if enhanced else 1,
        "enableBurstRefill": True,
        "dCacheBytes": 8192,
        "dCacheWays": 4 if enhanced else 1,
        "dCacheRefillBytes": 64,
        "dCacheWriteback": True,
        "dCacheWriteAllocate": enhanced,
        "dCacheMshrs": 2 if enhanced else 1,
        "storeBufferEntries": 8 if enhanced else 0,
        "loadQueueEntries": 2 if enhanced else 1,
        "fabricReadSlots": 3 if enhanced else 0,
        "l2CacheBytes": 0,
        "axiDataBits": 128,
        "issueWidth": 2,
        "enableM": True,
        "enableA": True,
        "enableC": True,
        "enableZicbom": True,
        "enableZicboz": True,
        "enableCounters": True,
        "enableInterrupts": True,
        "enableBranchPrediction": True,
        "branchPredictorEntries": 64,
        "memoryRegions": _ram_and_device_regions(),
    }


def cluster4_config() -> dict:
    return {
        "hartCount": 4,
        "virtualAddressBits": 0,
        "pmpEntries": 0,
        "iCacheBytes": 8192,
        "iCacheWays": 2,
        "enableBurstRefill": True,
        "dCacheBytes": 8192,
        "dCacheWays": 4,
        "dCacheRefillBytes": 64,
        "dCacheWriteback": True,
        "dCacheWriteAllocate": True,
        "dCacheMshrs": 2,
        "storeBufferEntries": 8,
        "loadQueueEntries": 2,
        "l2CacheBytes": 262144,
        "clusterInterconnect": True,
        "coherentDataBits": 256,
        "axiDataBits": 256,
        "issueWidth": 2,
        "enableM": True,
        "enableA": True,
        "enableZicbom": True,
        "enableZicboz": True,
        "enableCounters": True,
        "enableInterrupts": True,
        "enableBranchPrediction": True,
        "branchPredictorEntries": 64,
        "localInterruptBase": "33554432",
        "memoryRegions": _ram_and_device_regions(),
    }


def formal_lsu_config() -> dict:
    return {
        "hartCount": 1,
        "virtualAddressBits": 0,
        "pmpEntries": 0,
        "iCacheBytes": 0,
        "dCacheBytes": 8192,
        "dCacheWays": 4,
        "dCacheRefillBytes": 64,
        "dCacheWriteback": True,
        "dCacheWriteAllocate": True,
        "dCacheMshrs": 2,
        "storeBufferEntries": 4,
        "loadQueueEntries": 2,
        "l2CacheBytes": 0,
        "enableA": True,
        "enableZicbom": True,
        "enableZicboz": True,
        "memoryRegions": _ram_and_device_regions(),
    }


def formal_dcache_mshr4_config() -> dict:
    cfg = formal_lsu_config()
    cfg["dCacheMshrs"] = 4
    cfg["fabricReadSlots"] = 4
    return cfg


def pmp_ro_wa_config() -> dict:
    return {
        "hartCount": 1,
        "virtualAddressBits": 0,
        "pmpEntries": 16,
        "iCacheBytes": 8192,
        "iCacheWays": 2,
        "enableBurstRefill": True,
        "dCacheBytes": 8192,
        "dCacheWays": 4,
        "dCacheRefillBytes": 64,
        "dCacheWriteback": True,
        "dCacheWriteAllocate": True,
        "dCacheMshrs": 2,
        "storeBufferEntries": 8,
        "loadQueueEntries": 2,
        "fabricReadSlots": 3,
        "l2CacheBytes": 0,
        "axiDataBits": 128,
        "issueWidth": 2,
        "enableM": True,
        "enableA": True,
        "enableC": False,
        "enableUserMode": True,
        "enableInterrupts": True,
        "enableZicbom": False,
        "enableZicboz": False,
        "memoryRegions": _ram_and_device_regions(),
    }


def single_lq1_config() -> dict:
    cfg = single_config(enhanced=True)
    cfg["loadQueueEntries"] = 1
    return cfg


def formal_backend_config() -> dict:
    return {
        "hartCount": 1,
        "virtualAddressBits": 0,
        "pmpEntries": 0,
        "iCacheBytes": 0,
        "dCacheBytes": 0,
        "storeBufferEntries": 4,
        "loadQueueEntries": 2,
        "issueWidth": 2,
        "l2CacheBytes": 0,
        "enableM": False,
        "enableA": False,
        "memoryRegions": _ram_and_device_regions(),
    }


def build_rtl(cfg: dict, top: str, out_dir: Path, *, formal_layers: bool = False) -> Path:
    out_dir.mkdir(parents=True, exist_ok=True)
    cfg_path = out_dir / "config.json"
    cfg_path.write_text(json.dumps(cfg, indent=2) + "\n")
    rtl_dir = out_dir / "rtl"
    cmd = [
        "build-ditdah-a1",
        "--top", top,
        "--config", str(cfg_path),
        "--no-trace",
        "--formal-layers" if formal_layers else "--no-formal-layers",
        "--output", str(rtl_dir),
    ]
    subprocess.run(cmd, check=True, cwd=ROOT, stdout=subprocess.DEVNULL)
    return rtl_dir


def assemble_riscv(asm_text: str, out_dir: Path, name: str, *, march: str = "rv64imac_zicsr_zifencei_zicbom_zicboz") -> Path:
    out_dir.mkdir(parents=True, exist_ok=True)
    asm = out_dir / f"{name}.S"
    ld = out_dir / f"{name}.ld"
    elf = out_dir / f"{name}.elf"
    bin_path = out_dir / f"{name}.bin"
    asm.write_text(asm_text)
    ld.write_text(
        "ENTRY(_start)\n"
        "SECTIONS {\n"
        "  . = 0x0;\n"
        "  .text : { *(.text.init) *(.text*) }\n"
        "  . = 0x0800;\n"
        "  .icache_way0 : { *(.icache_way0) }\n"
        "  . = 0x1800;\n"
        "  .icache_way1 : { *(.icache_way1) }\n"
        "}\n"
    )
    prefix = next(
        (p for p in ("riscv64-unknown-elf-", "riscv64-none-elf-", "riscv64-elf-") if shutil.which(f"{p}gcc")),
        None,
    )
    if prefix is None:
        raise RuntimeError("No riscv64 bare-metal gcc found in PATH")
    subprocess.run(
        [f"{prefix}gcc", f"-march={march}", "-mabi=lp64", "-nostdlib", "-T", str(ld), str(asm), "-o", str(elf)],
        check=True,
    )
    subprocess.run([f"{prefix}objcopy", "-O", "binary", str(elf), str(bin_path)], check=True)
    return bin_path


STLF_ORDERING_ASM = r"""
    .section .text.init
    .globl _start
_start:
    # Mailbox at 0x00018000: [0]=magic 0x600DCAFE, [8]=fail_code (0=pass)
    li s10, 0x00018000

    # --- Test 1: Full-width and subset STLF (SD -> LD/LW/LWU/LH/LHU/LB/LBU) ---
    li s0, 0x00010000
    li t0, 0x1122334455667788
    sd t0, 0(s0)
    ld t1, 0(s0)
    li a0, 1
    bne t1, t0, fail

    lwu t1, 0(s0)
    li t2, 0x55667788
    li a0, 2
    bne t1, t2, fail

    lwu t1, 4(s0)
    li t2, 0x11223344
    li a0, 3
    bne t1, t2, fail

    lhu t1, 2(s0)
    li t2, 0x5566
    li a0, 4
    bne t1, t2, fail

    lb t1, 0(s0)           # 0x88 -> sign-extended -120
    li t2, -120
    li a0, 5
    bne t1, t2, fail

    lbu t1, 0(s0)          # 0x88
    li t2, 0x88
    li a0, 6
    bne t1, t2, fail

    # --- Test 2: Overlapping stores + per-byte merging + youngest-match STLF ---
    li s0, 0x00010020
    li t0, 0x0102030405060708
    sd t0, 0(s0)
    li t1, 0xAA
    sb t1, 0(s0)
    li t1, 0xBB
    sb t1, 1(s0)
    li t1, 0xCCDD
    sh t1, 2(s0)
    lw t2, 0(s0)
    li t3, 0xffffffffccddbbaa
    li a0, 10
    bne t2, t3, fail

    # Interleaved non-adjacent SB entries to same doubleword + youngest byte overwrite
    li s1, 0x00010040
    li s2, 0x00010060
    li t0, 0x11
    sb t0, 0(s1)
    li t0, 0x99887766
    sd t0, 0(s2)
    li t0, 0x22
    sb t0, 1(s1)
    li t0, 0x33
    sb t0, 0(s1)           # youngest overwrite of byte 0
    lhu t2, 0(s1)
    li t3, 0x2233
    li a0, 11
    bne t2, t3, fail

    # --- Test 3: Partial-width STLF (SB -> LH / LW / LD) ---
    li s0, 0x00010080
    li t0, 0xDEADBEEFCAFEBABE
    sd t0, 0(s0)
    fence rw, rw           # flush to cache/RAM so SB is empty

    li t1, 0x42
    sb t1, 0(s0)           # only byte 0 in SB; bytes 1..7 in cache/RAM
    lhu t2, 0(s0)
    li t3, 0xba42
    li a0, 20
    bne t2, t3, fail

    lh t2, 0(s0)
    li t3, 0xffffffffffffba42
    li a0, 21
    bne t2, t3, fail

    lwu t2, 0(s0)
    li t3, 0xcafeba42
    li a0, 22
    bne t2, t3, fail

    ld t2, 0(s0)
    li t3, 0xDEADBEEFCAFEBA42
    li a0, 23
    bne t2, t3, fail

    # Partial byte 3 -> LWU
    li t1, 0x77
    sb t1, 3(s0)
    lwu t2, 0(s0)
    li t3, 0x77feba42
    li a0, 24
    bne t2, t3, fail

    # Partial halfword bytes 4..5 -> LD
    li t1, 0x5566
    sh t1, 4(s0)
    ld t2, 0(s0)
    li t3, 0xDEAD556677FEBA42
    li a0, 25
    bne t2, t3, fail

    # --- Test 4: Drain before AMO, LR/SC, fence.i, cbo.zero/flush, Device ---
    li s0, 0x00010100
    li t0, 0x100
    sd t0, 0(s0)
    li t1, 5
    amoadd.d t2, t1, (s0)
    li t3, 0x100
    li a0, 30
    bne t2, t3, fail
    ld t2, 0(s0)
    li t3, 0x105
    li a0, 31
    bne t2, t3, fail

    # Store then immediate LR.D / SC.D
    li s0, 0x00010108
    li t0, 0x200
    sd t0, 0(s0)
    lr.d t2, (s0)
    li t3, 0x200
    li a0, 32
    bne t2, t3, fail
    addi t2, t2, 1
    sc.d t4, t2, (s0)
    li a0, 33
    bnez t4, fail
    ld t2, 0(s0)
    li t3, 0x201
    li a0, 34
    bne t2, t3, fail

    # Intervening buffered store invalidates LR reservation -> SC must fail
    lr.d t2, (s0)
    li t5, 0x999
    sd t5, 0(s0)
    li t6, 0x777
    sc.d t4, t6, (s0)
    li a0, 35
    beqz t4, fail
    ld t2, 0(s0)
    li t3, 0x999
    li a0, 36
    bne t2, t3, fail

    # Self-modifying code + fence.i
    li s0, 0x00010200
    li t0, 0x05a00513      # addi a0, zero, 0x5a
    sw t0, 0(s0)
    li t0, 0x00008067      # jalr zero, 0(ra)
    sw t0, 4(s0)
    fence.i
    jalr ra, 0(s0)
    mv t2, a0
    li t1, 0x5a
    li a0, 37
    bne t2, t1, fail

    # Buffered store followed by cbo.zero must leave entire 64B line zero
    li s0, 0x00010280
    li t0, -1
    sd t0, 0(s0)
    sd t0, 8(s0)
    cbo.zero (s0)
    ld t1, 0(s0)
    ld t2, 8(s0)
    or t1, t1, t2
    li a0, 38
    bnez t1, fail

    # Buffered RAM store followed by Device MMIO write (0x02000000)
    li s0, 0x00010300
    li s1, 0x02000000
    li t0, 0x12345678
    sd t0, 0(s0)
    sw t0, 0(s1)
    ld t1, 0(s0)
    li a0, 39
    bne t1, t0, fail

    # --- Test 5: 4-way L1D conflict residency + Write-Allocate + 2-way L1I ---
    # 8KiB 4-way L1D -> way size = 2048 (0x800). 4 ways share set 0 at 0x20000 + k*0x800.
    li s0, 0x00020000
    li s1, 0x00020800
    li s2, 0x00021000
    li s3, 0x00021800
    li t0, 1
    sd t0, 0(s0)
    li t0, 2
    sd t0, 0(s1)
    li t0, 3
    sd t0, 0(s2)
    li t0, 4
    sd t0, 0(s3)
    li t5, 32
    li t6, 0
1:
    ld t0, 0(s0)
    ld t1, 0(s1)
    ld t2, 0(s2)
    ld t3, 0(s3)
    addi t0, t0, 1
    addi t1, t1, 2
    addi t2, t2, 3
    addi t3, t3, 4
    sd t0, 0(s0)
    sd t1, 0(s1)
    sd t2, 0(s2)
    sd t3, 0(s3)
    addi t6, t6, 1
    blt t6, t5, 1b
    ld t0, 0(s0)
    ld t1, 0(s1)
    ld t2, 0(s2)
    ld t3, 0(s3)
    add t0, t0, t1
    add t0, t0, t2
    add t0, t0, t3
    # (1+32) + (2+64) + (3+96) + (4+128) = 33 + 66 + 99 + 132 = 330
    li t4, 330
    li a0, 40
    bne t0, t4, fail

    # 2-way L1I conflict test: alternating calls to 0x0800 and 0x1800
    li s4, 0
    li t5, 16
    li t6, 0
2:
    call icache_fn0
    add s4, s4, a0
    call icache_fn1
    add s4, s4, a0
    addi t6, t6, 1
    blt t6, t5, 2b
    li t4, 16 * (7 + 13)
    li a0, 41
    bne s4, t4, fail

    # Write-allocate cold line sweep: 16 lines x 8 doublewords
    li s0, 0x00030000
    li t5, 128
    li t6, 0
3:
    slli t0, t6, 3
    add t1, s0, t0
    addi t2, t6, 1
    sd t2, 0(t1)
    addi t6, t6, 1
    blt t6, t5, 3b
    li s4, 0
    li t6, 0
4:
    slli t0, t6, 3
    add t1, s0, t0
    ld t2, 0(t1)
    add s4, s4, t2
    addi t6, t6, 1
    blt t6, t5, 4b
    li t4, 8256            # sum(1..128) = 128*129/2
    li a0, 42
    bne s4, t4, fail

    # --- Test 6: 6-way dirty set thrash through 2-entry burst WBB + immediate re-read ---
    # 8KiB 4-way L1D -> way stride 0x800. Write 6 lines mapping to set 1 (0x40040 + k*0x800),
    # forcing >= 2 dirty evictions into WBB, then immediately re-read all 6 lines (WBB hazard).
    li s0, 0x00040040
    li t5, 6
    li t6, 0
5:
    slli t0, t6, 11        # k * 0x800
    add t1, s0, t0
    addi t2, t6, 0x10
    sd t2, 0(t1)
    addi t2, t2, 0x100
    sd t2, 24(t1)
    addi t2, t2, 0x200
    sd t2, 56(t1)
    addi t6, t6, 1
    blt t6, t5, 5b

    li s4, 0
    li t6, 0
6:
    slli t0, t6, 11
    add t1, s0, t0
    ld t2, 0(t1)
    add s4, s4, t2
    ld t2, 24(t1)
    add s4, s4, t2
    ld t2, 56(t1)
    add s4, s4, t2
    addi t6, t6, 1
    blt t6, t5, 6b
    # Per k in 0..5: (k+16) + (k+272) + (k+784) = 3*k + 1072 -> sum = 3*15 + 6*1072 = 6477
    li t4, 6477
    li a0, 43
    bne s4, t4, fail

    # PASS! Write magic at offset +56 (last word of 64B line) so cbo.flush writes payload first!
    sd zero, 8(s10)
    fence w, w
    li t0, 0x600DCAFE
    sd t0, 56(s10)
    cbo.flush (s10)
    fence rw, rw
done:
    wfi
    j done

fail:
    sd a0, 8(s10)
    fence w, w
    li t0, 0xBAD00000
    or t0, t0, a0
    sd t0, 56(s10)
    cbo.flush (s10)
    fence rw, rw
    ebreak

    .section .icache_way0, "ax"
    .globl icache_fn0
icache_fn0:
    li a0, 7
    ret

    .section .icache_way1, "ax"
    .globl icache_fn1
icache_fn1:
    li a0, 13
    ret
"""


IPC_BENCH_ASM = r"""
    .section .text.init
    .globl _start
_start:
    # Mailbox at 0x00018000: [0]=magic, [8]=cycles, [16]=instret, [24]=checksum
    li s10, 0x00018000
    fence rw, rw
    rdcycle s8
    rdinstret s9

    # Kernel 1: Cold streaming stores (32 lines x 8 words = 256 stores) + immediate STLF check
    li s0, 0x00040000
    li t5, 32
    li t6, 0
    li s7, 0
1:
    addi t0, t6, 1
    addi t1, t6, 2
    addi t2, t6, 3
    addi t3, t6, 4
    sd t0, 0(s0)
    sd t1, 8(s0)
    sd t2, 16(s0)
    sd t3, 24(s0)
    sd t0, 32(s0)
    sd t1, 40(s0)
    sd t2, 48(s0)
    sd t3, 56(s0)
    ld t4, 0(s0)           # immediate STLF / L1D hit
    add s7, s7, t4
    ld t4, 56(s0)          # immediate STLF / L1D hit
    add s7, s7, t4
    addi s0, s0, 64
    addi t6, t6, 1
    blt t6, t5, 1b

    # Kernel 2: 4-way set-conflict load/store kernel (8KiB 4-way stride = 0x800)
    li s0, 0x00050000
    li s1, 0x00050800
    li s2, 0x00051000
    li s3, 0x00051800
    sd zero, 0(s0)
    sd zero, 0(s1)
    sd zero, 0(s2)
    sd zero, 0(s3)
    li t5, 48
    li t6, 0
2:
    ld t0, 0(s0)
    ld t1, 0(s1)
    ld t2, 0(s2)
    ld t3, 0(s3)
    addi t0, t0, 1
    addi t1, t1, 3
    addi t2, t2, 5
    addi t3, t3, 7
    sd t0, 0(s0)
    sd t1, 0(s1)
    sd t2, 0(s2)
    sd t3, 0(s3)
    add t0, t0, t1
    add t2, t2, t3
    add s7, s7, t0
    add s7, s7, t2
    addi t6, t6, 1
    blt t6, t5, 2b

    # Kernel 3: 2-way L1I alternating hot call loop + store bursts
    li s0, 0x00060000
    li t5, 24
    li t6, 0
3:
    call icache_fn0
    add s7, s7, a0
    sd s7, 0(s0)
    sd t6, 8(s0)
    call icache_fn1
    add s7, s7, a0
    sd s7, 16(s0)
    sd t6, 24(s0)
    addi s0, s0, 64
    addi t6, t6, 1
    blt t6, t5, 3b

    fence rw, rw
    rdcycle t0
    rdinstret t1
    sub t0, t0, s8
    sub t1, t1, s9

    sd t0, 8(s10)
    sd t1, 16(s10)
    sd s7, 24(s10)
    fence w, w
    li t2, 0x600DCAFE
    sd t2, 56(s10)
    cbo.flush (s10)
    fence rw, rw
done:
    wfi
    j done

    .section .icache_way0, "ax"
    .globl icache_fn0
icache_fn0:
    li a0, 7
    ret

    .section .icache_way1, "ax"
    .globl icache_fn1
icache_fn1:
    li a0, 13
    ret
"""


LITMUS_4CORE_ASM = r"""
    .section .text.init
    .globl _start
_start:
    csrr s0, mhartid
    # Shared regions (distinct 64B lines):
    # 0x00010000: mailbox [0]=magic, [8]=fail_code, [16]=lrsc_cnt, [24]=mp_ok, [32]=sb_ok, [40]=lb_ok, [48]=snoop_ok
    # 0x00010100: MP_DATA
    # 0x00010140: MP_FLAG
    # 0x00010180: MP_ACK
    # 0x00010200: SB_X
    # 0x00010240: SB_Y
    # 0x00010280: SB_GO
    # 0x000102C0: SB_R0, [8]=SB_R1
    # 0x00010300: SB_DONE0
    # 0x00010340: SB_DONE1
    # 0x00010400: LB_X
    # 0x00010440: LB_Y
    # 0x00010480: LB_GO
    # 0x000104C0: LB_R0, [8]=LB_R1
    # 0x00010500: LB_DONE0
    # 0x00010540: LB_DONE1
    # 0x00010600: LRSC_CNT
    # 0x00010640: LRSC_DONE
    # 0x00010700: SNOOP_FLAG
    # 0x00010740: SNOOP_ACK
    # 0x00010780: SNOOP_DUMMY

    # ==========================================================
    # 1. All 4 harts: LR.D / SC.D contention (32 iters x 4 = 128)
    # ==========================================================
    li t0, 0x00010600
    li t1, 32
    li t2, 0
1:
    lr.d t3, (t0)
    addi t3, t3, 1
    sc.d t4, t3, (t0)
    bnez t4, 1b
    addi t2, t2, 1
    blt t2, t1, 1b

    li t0, 0x00010640
    li t1, 1
    amoadd.d zero, t1, (t0)

    # Harts 2 & 3 finish after LR/SC contention
    li t1, 2
    bge s0, t1, park_hart

    # ==========================================================
    # 2. Litmus MP (Message Passing): Hart 0 -> Hart 1, 64 iters
    # ==========================================================
    li s1, 0x00010100      # MP_DATA
    li s2, 0x00010140      # MP_FLAG
    li s3, 0x00010180      # MP_ACK
    li t5, 64
    li t6, 1
    bnez s0, mp_h1
mp_h0:
    sd t6, 0(s1)           # DATA = iter
    fence w, w             # MUST drain Store Buffer!
    sd t6, 0(s2)           # FLAG = iter
2:
    ld t0, 0(s3)           # wait ACK == iter
    bne t0, t6, 2b
    addi t6, t6, 1
    ble t6, t5, mp_h0
    j sb_start

mp_h1:
3:
    ld t0, 0(s2)           # spin FLAG == iter
    bne t0, t6, 3b
    fence r, r
    ld t1, 0(s1)           # read DATA
    li a0, 101
    bne t1, t6, fail
    sd t6, 0(s3)           # ACK = iter
    addi t6, t6, 1
    ble t6, t5, mp_h1
    j sb_start

    # ==========================================================
    # 3. Litmus SB (Store Buffering with fence rw, rw), 64 iters
    # ==========================================================
sb_start:
    li s1, 0x00010200      # SB_X
    li s2, 0x00010240      # SB_Y
    li s3, 0x00010280      # SB_GO
    li s4, 0x000102C0      # SB_R0/R1
    li s5, 0x00010300      # SB_DONE0
    li s6, 0x00010340      # SB_DONE1
    li t5, 64
    li t6, 1
    bnez s0, sb_h1
sb_h0:
    sd zero, 0(s1)
    sd zero, 0(s2)
    fence rw, rw
    sd t6, 0(s3)           # signal GO = iter
    li t0, 1
    sd t0, 0(s1)           # X = 1
    fence rw, rw           # MUST drain SB before reading Y!
    ld t1, 0(s2)           # r0 = Y
    sd t1, 0(s4)
    sd t6, 0(s5)           # DONE0 = iter
4:
    ld t2, 0(s6)           # wait DONE1 == iter
    bne t2, t6, 4b
    ld t3, 8(s4)           # r1
    or t4, t1, t3          # (r0 == 0 && r1 == 0) is FORBIDDEN!
    li a0, 102
    beqz t4, fail
    addi t6, t6, 1
    ble t6, t5, sb_h0
    j lb_start

sb_h1:
5:
    ld t0, 0(s3)           # wait GO == iter
    bne t0, t6, 5b
    li t0, 1
    sd t0, 0(s2)           # Y = 1
    fence rw, rw           # MUST drain SB before reading X!
    ld t1, 0(s1)           # r1 = X
    sd t1, 8(s4)
    fence w, w
    sd t6, 0(s6)           # DONE1 = iter
    addi t6, t6, 1
    ble t6, t5, sb_h1
    j lb_start

    # ==========================================================
    # 4. Litmus LB (Load Buffering with fence r, w), 64 iters
    # ==========================================================
lb_start:
    li s1, 0x00010400      # LB_X
    li s2, 0x00010440      # LB_Y
    li s3, 0x00010480      # LB_GO
    li s4, 0x000104C0      # LB_R0/R1
    li s5, 0x00010500      # LB_DONE0
    li s6, 0x00010540      # LB_DONE1
    li t5, 64
    li t6, 1
    bnez s0, lb_h1
lb_h0:
    sd zero, 0(s1)
    sd zero, 0(s2)
    fence rw, rw
    sd t6, 0(s3)           # GO = iter
    ld t1, 0(s1)           # r0 = X
    fence r, w
    li t0, 1
    sd t0, 0(s2)           # Y = 1
    sd t1, 0(s4)
    sd t6, 0(s5)           # DONE0 = iter
6:
    ld t2, 0(s6)
    bne t2, t6, 6b
    ld t3, 8(s4)           # r1
    and t4, t1, t3         # (r0 == 1 && r1 == 1) is FORBIDDEN!
    li a0, 103
    bnez t4, fail
    addi t6, t6, 1
    ble t6, t5, lb_h0
    j snoop_start

lb_h1:
7:
    ld t0, 0(s3)
    bne t0, t6, 7b
    ld t1, 0(s2)           # r1 = Y
    fence r, w
    li t0, 1
    sd t0, 0(s1)           # X = 1
    sd t1, 8(s4)
    fence w, w
    sd t6, 0(s6)
    addi t6, t6, 1
    ble t6, t5, lb_h1
    j snoop_start

    # ==========================================================
    # 5. External Snoop SB Drain (NO trailing fence on store!)
    # ==========================================================
snoop_start:
    li s1, 0x00010700      # SNOOP_FLAG
    li s2, 0x00010740      # SNOOP_ACK
    li s3, 0x00010780      # SNOOP_DUMMY (unrelated line)
    li t5, 32
    li t6, 1
    bnez s0, snoop_h1
snoop_h0:
    sd t6, 0(s1)           # NO FENCE! Hart 1's snoop must force prompt SB drain!
8:
    ld t0, 0(s3)           # keep LSU busy with loads on unrelated line
    ld t1, 0(s2)           # poll ACK == iter
    bne t1, t6, 8b
    addi t6, t6, 1
    ble t6, t5, snoop_h0
    j finish_h0

snoop_h1:
9:
    ld t0, 0(s1)           # snoops Hart 0's SNOOP_FLAG line
    bne t0, t6, 9b
    sd t6, 0(s2)           # reply ACK = iter (also no fence!)
    addi t6, t6, 1
    ble t6, t5, snoop_h1
    j park_hart

finish_h0:
    # Wait for all 4 harts' LR/SC contention to complete
    li t0, 0x00010640
10:
    ld t1, 0(t0)
    li t2, 4
    blt t1, t2, 10b

    li t0, 0x00010600
    ld t3, 0(t0)
    li t4, 128
    li a0, 104
    bne t3, t4, fail

    li s10, 0x00010000
    sd zero, 8(s10)
    sd t3, 16(s10)
    li t1, 64
    sd t1, 24(s10)
    sd t1, 32(s10)
    sd t1, 40(s10)
    li t1, 32
    sd t1, 48(s10)
    fence w, w
    li t0, 0x600DCAFE
    sd t0, 56(s10)
    cbo.flush (s10)
    fence rw, rw

park_hart:
    wfi
    j park_hart

fail:
    li s10, 0x00010000
    sd a0, 8(s10)
    fence w, w
    li t0, 0xBAD00000
    or t0, t0, a0
    sd t0, 56(s10)
    cbo.flush (s10)
    fence rw, rw
    ebreak
"""


def make_axi_sim_cpp(axi_data_bits: int, mailbox_addr: int, max_cycles: int, read_latency: int, *, has_time_tick: bool) -> str:
    beat_bytes = axi_data_bits // 8
    words32 = axi_data_bits // 32
    addr_mask = beat_bytes - 1
    time_tick_init = "    dut->timeTick_tick = 0;\n" if has_time_tick else ""
    time_tick_step = "        dut->timeTick_tick = ((cyc & 7) == 0) ? 1 : 0;\n" if has_time_tick else ""
    strb_expr = (
        f"uint64_t strb = dut->axi_w_bits_strb;"
        if beat_bytes <= 8
        else f"uint64_t strb = static_cast<uint64_t>(dut->axi_w_bits_strb);"
    )
    return f"""// SPDX-FileCopyrightText: 2026 Huang Rui <vowstar@gmail.com>
// SPDX-License-Identifier: MIT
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

int main(int argc, char** argv) {{
    Verilated::commandArgs(argc, argv);
    if (argc < 2) {{ fprintf(stderr, "Usage: %s <bin>\\n", argv[0]); return 2; }}
    auto* dut = new VDitDahA1;
    std::vector<uint8_t> mem(16 * 1024 * 1024, 0);
    std::ifstream f(argv[1], std::ios::binary);
    if (!f) {{ fprintf(stderr, "Cannot open %s\\n", argv[1]); return 2; }}
    f.read(reinterpret_cast<char*>(mem.data()), mem.size());

    auto read64 = [&](uint64_t addr) -> uint64_t {{
        uint64_t v = 0;
        if (addr + 8 <= mem.size()) memcpy(&v, &mem[addr], 8);
        return v;
    }};

    dut->reset_reset = 1;
{time_tick_init}    dut->axi_ar_ready = 1;
    dut->axi_aw_ready = 1;
    dut->axi_w_ready = 1;
    dut->axi_r_valid = 0;
    dut->axi_b_valid = 0;
    for (int i = 0; i < 6; i++) {{
        dut->clock_clock = 0; dut->eval();
        dut->clock_clock = 1; dut->eval();
    }}
    dut->reset_reset = 0;

    std::deque<ReadTxn> rd_q;
    bool wr_active = false;
    uint64_t wr_addr = 0;
    uint32_t wr_id = 0, wr_len = 0, wr_beat = 0;
    bool wr_lock = false;
    bool b_pend = false;
    uint32_t b_id = 0;
    uint32_t b_resp = 0;
    int b_delay = 0;
    uint64_t total_ar = 0, total_aw = 0, dev_writes = 0, trap_cnt = 0;
    uint64_t last_aw_addr = 0, last_ar_addr = 0;
    const uint64_t mbox = {mailbox_addr}ULL;

    for (uint64_t cyc = 0; cyc < {max_cycles}ULL; cyc++) {{
{time_tick_step}        dut->axi_ar_ready = (rd_q.size() < 8) ? 1 : 0;
        dut->axi_aw_ready = (!wr_active && !b_pend) ? 1 : 0;
        dut->axi_w_ready = wr_active ? 1 : 0;

        dut->axi_r_valid = 0;
        if (!rd_q.empty() && rd_q.front().delay <= 0) {{
            auto& t = rd_q.front();
            dut->axi_r_valid = 1;
            dut->axi_r_bits_id = t.id;
            dut->axi_r_bits_resp = t.lock ? 1u : 0u;
            dut->axi_r_bits_last = (t.beat == t.len) ? 1 : 0;
            uint64_t base = (t.addr & ~{addr_mask}ULL) + t.beat * {beat_bytes}ULL;
            for (int w = 0; w < {words32}; w++) {{
                uint32_t word32 = 0;
                if (base + w * 4 + 4 <= mem.size()) memcpy(&word32, &mem[base + w * 4], 4);
                dut->axi_r_bits_data[w] = word32;
            }}
        }}
        dut->axi_b_valid = (b_pend && b_delay <= 0) ? 1 : 0;
        dut->axi_b_bits_id = b_id;
        dut->axi_b_bits_resp = b_resp;

        dut->clock_clock = 0; dut->eval();

        bool ar_fire = dut->axi_ar_valid && dut->axi_ar_ready;
        bool r_fire = dut->axi_r_valid && dut->axi_r_ready;
        bool aw_fire = dut->axi_aw_valid && dut->axi_aw_ready;
        bool w_fire = dut->axi_w_valid && dut->axi_w_ready;
        bool b_fire = dut->axi_b_valid && dut->axi_b_ready;

        if (ar_fire) {{
            rd_q.push_back({{dut->axi_ar_bits_addr, dut->axi_ar_bits_id, dut->axi_ar_bits_len, 0, {read_latency}, dut->axi_ar_bits_lock != 0}});
            last_ar_addr = dut->axi_ar_bits_addr;
            total_ar++;
        }}
        if (aw_fire) {{
            wr_active = true;
            wr_addr = dut->axi_aw_bits_addr;
            wr_id = dut->axi_aw_bits_id;
            wr_len = dut->axi_aw_bits_len;
            wr_lock = dut->axi_aw_bits_lock != 0;
            wr_beat = 0;
            last_aw_addr = wr_addr;
            total_aw++;
        }}
        if (w_fire) {{
            uint64_t base = (wr_addr & ~{addr_mask}ULL) + wr_beat * {beat_bytes}ULL;
            {strb_expr}
            if (base >= 0x02000000ULL && base < 0x02010000ULL) {{
                dev_writes++;
            }} else {{
                for (int b = 0; b < {beat_bytes}; b++) {{
                    if ((strb >> b) & 1ULL) {{
                        uint32_t w32 = dut->axi_w_bits_data[b / 4];
                        uint8_t val = (w32 >> ((b % 4) * 8)) & 0xff;
                        if (base + b < mem.size()) mem[base + b] = val;
                    }}
                }}
            }}
            if (dut->axi_w_bits_last) {{
                wr_active = false;
                b_pend = true;
                b_id = wr_id;
                b_resp = wr_lock ? 1u : 0u;
                b_delay = {max(1, read_latency // 2)};
            }} else {{
                wr_beat++;
            }}
        }}
        if (r_fire) {{
            auto& t = rd_q.front();
            if (t.beat == t.len) rd_q.pop_front();
            else t.beat++;
        }}
        if (b_fire) b_pend = false;

        for (auto& t : rd_q) if (t.delay > 0) t.delay--;
        if (b_pend && b_delay > 0) b_delay--;

        dut->clock_clock = 1; dut->eval();
        if (dut->status_trap) trap_cnt++;

        uint64_t magic = read64(mbox + 56);
        if (magic == 0x600DCAFEULL) {{
            printf("{{\\"status\\":\\"PASS\\",\\"simCycles\\":%llu,\\"w1\\":%llu,\\"w2\\":%llu,\\"w3\\":%llu,\\"w4\\":%llu,\\"w5\\":%llu,\\"w6\\":%llu,\\"ar\\":%llu,\\"aw\\":%llu,\\"devWrites\\":%llu}}\\n",
                (unsigned long long)cyc,
                (unsigned long long)read64(mbox + 8),
                (unsigned long long)read64(mbox + 16),
                (unsigned long long)read64(mbox + 24),
                (unsigned long long)read64(mbox + 32),
                (unsigned long long)read64(mbox + 40),
                (unsigned long long)read64(mbox + 48),
                (unsigned long long)total_ar,
                (unsigned long long)total_aw,
                (unsigned long long)dev_writes);
            delete dut;
            return 0;
        }}
        if ((magic & 0xFFFF0000ULL) == 0xBAD00000ULL) {{
            fprintf(stderr, "FAIL at cycle %llu code=%llu traps=%llu last_ar=0x%llx last_aw=0x%llx\\n",
                (unsigned long long)cyc, (unsigned long long)read64(mbox + 8),
                (unsigned long long)trap_cnt, (unsigned long long)last_ar_addr, (unsigned long long)last_aw_addr);
            delete dut;
            return 1;
        }}
    }}
    fprintf(stderr, "TIMEOUT after {max_cycles} cycles (magic=0x%llx, ar=%llu, aw=%llu, traps=%llu, last_ar=0x%llx, last_aw=0x%llx, ar_v=%d, aw_v=%d, r_v=%d, b_v=%d, rd_q=%zu, sleep=%d)\\n",
        (unsigned long long)read64(mbox + 56), (unsigned long long)total_ar, (unsigned long long)total_aw,
        (unsigned long long)trap_cnt, (unsigned long long)last_ar_addr, (unsigned long long)last_aw_addr,
        (int)dut->axi_ar_valid, (int)dut->axi_aw_valid, (int)dut->axi_r_valid, (int)dut->axi_b_valid,
        rd_q.size(), (int)dut->status_sleep);
    delete dut;
    return 1;
}}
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


def _read_list(path: Path) -> list[str]:
    if not path.is_file():
        return []
    return [line.strip() for line in path.read_text().splitlines() if line.strip()]


def write_sby_task(
    rtl_dir: Path,
    top: str,
    sby_name: str,
    *,
    mode: str,
    depth: int,
    solver: str,
    include_safety: bool,
    include_cover: bool,
    top_only: bool = False,
) -> bool:
    import re as _re
    rtl_names = _read_list(rtl_dir / "filelist.f")
    formal_dir = rtl_dir / "formal"
    selected: list[str] = []

    def filter_top(names: list[str]) -> list[str]:
        return [n for n in names if n.startswith(f"{top}_") or n.startswith(f"layers-{top}-")]

    if include_safety:
        safety = _read_list(formal_dir / "safety.f")
        selected.extend(filter_top(safety) if top_only else safety)
    assumes = _read_list(formal_dir / "assume.f")
    selected.extend(filter_top(assumes) if top_only else assumes)
    if include_cover:
        covers = _read_list(formal_dir / "cover.f")
        selected.extend(filter_top(covers) if top_only else covers)

    if include_cover and not any("Cover" in n for n in selected):
        return False

    seen: set[str] = set()
    formal_files: list[Path] = []
    for n in selected:
        if n not in seen:
            seen.add(n)
            formal_files.append(formal_dir / n)

    included_layers: set[str] = set()
    for src in formal_files:
        if src.name.startswith("layers-"):
            for m in _re.finditer(r'`include\s+"([^"]+)"', src.read_text()):
                included_layers.add(m.group(1))
    top_formal = [src for src in formal_files if src.name not in included_layers]
    extra_headers = [src for src in formal_files if src.name in included_layers]
    header_files = sorted(formal_dir.glob("layers-*-Formal.sv")) if formal_dir.is_dir() else []

    if top_only:
        stripped_top: list[Path] = []
        for src in top_formal:
            if src.name.startswith(f"layers-{top}-"):
                filtered = "\n".join(
                    ln for ln in src.read_text().splitlines()
                    if not ln.lstrip().startswith("`include ")
                ) + "\n"
                dst = rtl_dir / f"toponly_{src.name}"
                dst.write_text(filtered)
                stripped_top.append(dst)
            else:
                stripped_top.append(src)
        top_formal = stripped_top
        extra_headers = []
        header_files = [h for h in header_files if h.name.startswith(f"layers-{top}-")]

    reset_sv = rtl_dir / "ditdah_formal_sync_reset.sv"
    reset_sv.write_text(
        SYNC_RESET_SV
        + f"bind {top} ditdah_formal_sync_reset u_ditdah_formal_sync_reset (.clock(clock), .reset(reset));\n"
    )

    slang_inputs = [*rtl_names, *(p.name for p in top_formal), reset_sv.name]
    file_entries: list[str] = []
    for name in rtl_names:
        file_entries.append(name)
    for p in [*top_formal, *extra_headers, *header_files]:
        rel = p.name if p.parent == rtl_dir else f"formal/{p.name}"
        if rel not in file_entries:
            file_entries.append(rel)
    file_entries.append(reset_sv.name)

    extra_chformal = "\nchformal -cover -remove" if (mode == "bmc" and not include_cover) else ""
    sby = f"""[options]
mode {mode}
depth {depth}
vcd off

[engines]
smtbmc {solver}

[script]
plugin -i slang
read_slang --top {top} -I . {' '.join(slang_inputs)}
prep -top {top}{extra_chformal}

[files]
{chr(10).join(file_entries)}
"""
    (rtl_dir / sby_name).write_text(sby)
    return True


def write_yosys_depth_script(out_path: Path, top: str, sv_files: list[str]) -> None:
    files_str = " ".join(sv_files)
    script = f"""read_slang --top {top} {files_str}
hierarchy -check -top {top}
proc; opt; memory -nomap; opt
techmap; opt
abc -g AND,NAND,OR,NOR,XOR,XNOR -script +strash;balance;dc2;balance;rewrite;balance
ltp -noff
stat
"""
    out_path.write_text(script)


def write_yosys_lut6_script(out_path: Path, top: str, sv_files: list[str]) -> None:
    files_str = " ".join(sv_files)
    script = f"""read_slang --top {top} {files_str}
hierarchy -check -top {top}
proc; opt; memory -nomap; opt
techmap; opt
abc -lut 6
ltp -noff
stat
"""
    out_path.write_text(script)


PMP_RO_WA_ASM = r"""
    .section .text.init
    .globl _start
_start:
    li s10, 0x00018000
    li s8, 0                # trapped RO store count
    li s0, 0x00010000       # RO region warm line
    li s1, 0x00010100       # RO region cold line
    li s2, 0x00012000       # RW region cold line

    # Initialize sentinels in M-mode (unlocked PMP allows M-mode writes)
    li t0, 0xCAFEBABE12345678
    sd t0, 0(s0)
    sd zero, 0(s1)
    sd zero, 0(s2)
    fence rw, rw

    # Evict s1 (0x00010100, set 4) so s1 is guaranteed cold in 4-way 8KiB D$
    li t1, 0x00010900
    ld zero, 0(t1)
    li t1, 0x00011100
    ld zero, 0(t1)
    li t1, 0x00011900
    ld zero, 0(t1)
    li t1, 0x00012100
    ld zero, 0(t1)
    li t1, 0x00012900
    ld zero, 0(t1)

    # Configure PMP TOR regions:
    #   entry 0: [0x00000000, 0x00010000) RWX (0x0F)
    #   entry 1: [0x00010000, 0x00011000) R-only (0x09)
    #   entry 2: [0x00011000, 0x00020000) RW (0x0B)
    li t0, 0x4000
    csrw pmpaddr0, t0
    li t0, 0x4400
    csrw pmpaddr1, t0
    li t0, 0x8000
    csrw pmpaddr2, t0
    li t0, 0x000B090F
    csrw pmpcfg0, t0

    la t0, trap_handler
    csrw mtvec, t0

    # Enter U-mode via mret (clear mstatus.MPP bits [12:11])
    li t0, 0x1800
    csrc mstatus, t0
    la t0, u_mode_entry
    csrw mepc, t0
    mret

u_mode_entry:
    # 1. Read from RO region must succeed
    ld t1, 0(s0)
    li t2, 0xCAFEBABE12345678
    bne t1, t2, u_fail

    # 2. Store to RW cold line (write-allocate) must succeed
    li t3, 0x1122334455667788
    sd t3, 0(s2)
    ld t4, 0(s2)
    bne t4, t3, u_fail

    # 3. Store to RO warm line must trap (cause 7, tval = s0)
    li t5, 0xBAD0BAD0BAD0BAD0
ro_store_1:
    sd t5, 0(s0)

    # 4. Byte store to RO cold line must trap (cause 7, tval = s1)
    li t5, 0xAA
ro_store_2:
    sb t5, 0(s1)

    # 5. Return to M-mode via ecall
    ecall

u_fail:
    li a0, 99
    ecall

    .align 2
trap_handler:
    csrr t0, mcause
    li t1, 8
    beq t0, t1, handle_ecall

    # Must be Store/AMO access fault (mcause == 7)
    li t1, 7
    li a0, 1
    bne t0, t1, m_fail

    csrr t2, mepc
    csrr t3, mtval
    la t4, ro_store_1
    beq t2, t4, check_ro1
    la t4, ro_store_2
    beq t2, t4, check_ro2
    li a0, 2
    j m_fail

check_ro1:
    li a0, 3
    bne t3, s0, m_fail
    # Verify RO sentinel was NOT overwritten
    ld t5, 0(s0)
    li t6, 0xCAFEBABE12345678
    li a0, 4
    bne t5, t6, m_fail
    j advance_mepc

check_ro2:
    li a0, 5
    bne t3, s1, m_fail
    # Verify RO cold line remained zero
    ld t5, 0(s1)
    li a0, 6
    bnez t5, m_fail

advance_mepc:
    addi s8, s8, 1
    addi t2, t2, 4
    csrw mepc, t2
    mret

handle_ecall:
    li t1, 2
    li a0, 7
    bne s8, t1, m_fail
    # Final check that RW store committed cleanly
    ld t5, 0(s2)
    li t6, 0x1122334455667788
    li a0, 8
    bne t5, t6, m_fail
    sd s8, 8(s10)
    li t0, 0x600DCAFE
    sd t0, 56(s10)
    j flush_mbox

m_fail:
    sd a0, 8(s10)
    li t0, 0xBAD00001
    sd t0, 56(s10)

flush_mbox:
    fence rw, rw
    # Evict mailbox cache line (0x00018000, set 0) by reading 6 conflicting tags at set 0
    li t1, 0x00018800
    ld zero, 0(t1)
    li t1, 0x00019000
    ld zero, 0(t1)
    li t1, 0x00019800
    ld zero, 0(t1)
    li t1, 0x0001a000
    ld zero, 0(t1)
    li t1, 0x0001a800
    ld zero, 0(t1)
    li t1, 0x0001b000
    ld zero, 0(t1)
    fence rw, rw
done_loop:
    wfi
    j done_loop
"""


def stage_all(stage_dir: Path) -> dict:
    if stage_dir.exists():
        shutil.rmtree(stage_dir)
    stage_dir.mkdir(parents=True)
    t0 = monotonic()
    rtl_times = {}

    for name, cfg, top, fl in [
        ("single_enh", single_config(enhanced=True), "DitDahA1", False),
        ("single_base", single_config(enhanced=False), "DitDahA1", False),
        ("single_lq1", single_lq1_config(), "DitDahA1", False),
        ("pmp_ro_wa", pmp_ro_wa_config(), "DitDahA1", False),
        ("cluster4", cluster4_config(), "DitDahA1", False),
        ("formal_lsu", formal_lsu_config(), "DitDahA1Lsu", True),
        ("formal_dcache", formal_lsu_config(), "DitDahA1DataCache", True),
        ("formal_dcache_mshr4", formal_dcache_mshr4_config(), "DitDahA1DataCache", True),
        ("formal_backend", formal_backend_config(), "DitDahA1Backend", True),
        ("depth_lsu", formal_lsu_config(), "DitDahA1Lsu", False),
        ("depth_dcache", formal_lsu_config(), "DitDahA1DataCache", False),
    ]:
        ts = monotonic()
        build_rtl(cfg, top, stage_dir / name, formal_layers=fl)
        rtl_times[name] = round(monotonic() - ts, 2)

    ic_rtl = stage_dir / "depth_icache" / "rtl"
    ic_rtl.mkdir(parents=True, exist_ok=True)
    for sv in (stage_dir / "single_enh" / "rtl").glob("*.sv"):
        if sv.name == "DitDahA1InstructionCache.sv" or sv.name.startswith("instructions_") or sv.name.startswith("tags_"):
            shutil.copy2(sv, ic_rtl / sv.name)

    bins_dir = stage_dir / "bins"
    assemble_riscv(STLF_ORDERING_ASM, bins_dir, "stlf_ordering")
    assemble_riscv(IPC_BENCH_ASM, bins_dir, "ipc_bench")
    assemble_riscv(PMP_RO_WA_ASM, bins_dir, "pmp_ro_wa", march="rv64ima_zicsr_zifencei")
    assemble_riscv(LITMUS_4CORE_ASM, bins_dir, "litmus_4core", march="rv64ima_zicsr_zifencei_zicbom_zicboz")

    (stage_dir / "single_enh" / "sim_main.cpp").write_text(
        make_axi_sim_cpp(128, 0x00018000, 300000, 12, has_time_tick=False)
    )
    (stage_dir / "single_base" / "sim_main.cpp").write_text(
        make_axi_sim_cpp(128, 0x00018000, 300000, 12, has_time_tick=False)
    )
    (stage_dir / "single_lq1" / "sim_main.cpp").write_text(
        make_axi_sim_cpp(128, 0x00018000, 300000, 12, has_time_tick=False)
    )
    (stage_dir / "pmp_ro_wa" / "sim_main.cpp").write_text(
        make_axi_sim_cpp(128, 0x00018000, 300000, 12, has_time_tick=False)
    )
    (stage_dir / "cluster4" / "sim_main.cpp").write_text(
        make_axi_sim_cpp(256, 0x00010000, 500000, 12, has_time_tick=True)
    )

    # Emit SBY files for formal checks (safety BMC + cover)
    for unit_dir, top, depth, top_only in [
        ("formal_lsu", "DitDahA1Lsu", 10, False),
        ("formal_dcache", "DitDahA1DataCache", 10, False),
        ("formal_dcache_mshr4", "DitDahA1DataCache", 8, False),
        ("formal_backend", "DitDahA1Backend", 6, True),
    ]:
        rdir = stage_dir / unit_dir / "rtl"
        sby_solver = "yices" if shutil.which("yices-smt2") else ("bitwuzla" if shutil.which("bitwuzla") else "z3")
        write_sby_task(rdir, top, "bmc.sby", mode="bmc", depth=depth, solver=sby_solver,
                       include_safety=True, include_cover=False, top_only=top_only)
        write_sby_task(rdir, top, "cover.sby", mode="cover", depth=depth + 4, solver=sby_solver,
                       include_safety=False, include_cover=True, top_only=top_only)

    # Emit Yosys logic-depth scripts
    for unit_dir, top in [
        ("depth_lsu", "DitDahA1Lsu"),
        ("depth_dcache", "DitDahA1DataCache"),
        ("depth_icache", "DitDahA1InstructionCache"),
    ]:
        rdir = stage_dir / unit_dir / "rtl"
        svs = sorted(p.name for p in rdir.glob("*.sv") if not p.name.startswith("layers-"))
        write_yosys_depth_script(rdir / "depth_and.ys", top, svs)
        write_yosys_lut6_script(rdir / "depth_lut6.ys", top, svs)

    return {"rtlGenSeconds": rtl_times, "stageTotalSeconds": round(monotonic() - t0, 2)}


REMOTE_RUNNER = r"""#!/usr/bin/env python3
import json, os, re, subprocess, sys
from pathlib import Path
from concurrent.futures import ThreadPoolExecutor

WORK = Path(sys.argv[1]).resolve()
GCC_RPATH = sys.argv[2] if len(sys.argv) > 2 else ""

def run(cmd, cwd):
    p = subprocess.run(cmd, cwd=str(cwd), stdout=subprocess.PIPE, stderr=subprocess.PIPE, universal_newlines=True)
    if p.returncode != 0:
        raise RuntimeError(f"CMD FAILED ({p.returncode}): {' '.join(cmd)}\nSTDOUT:\n{p.stdout[-2000:]}\nSTDERR:\n{p.stderr[-2000:]}")
    return p.stdout

def build_and_run_verilator(name, top, bin_names):
    d = WORK / name
    rdir = d / "rtl"
    svs = sorted(str(p) for p in rdir.glob("*.sv") if not p.name.startswith("layers-"))
    vcmd = [
        "verilator", "--cc", "--exe", "--build", "--main",
        "--top-module", top,
        "--x-assign", "fast", "--x-initial", "fast", "--noassert",
        "-Wno-fatal", "-O1", "-CFLAGS", "-O1",
        "-j", "8", "--build-jobs", "8",
        "-MAKEFLAGS", "PYTHON3=python3",
        "--Mdir", str(d / "obj"),
    ]
    # Note: we supply our own sim_main.cpp so omit --main!
    vcmd.remove("--main")
    if GCC_RPATH:
        vcmd += ["-LDFLAGS", f"-Wl,-rpath,{GCC_RPATH}"]
    vcmd += svs + [str(d / "sim_main.cpp")]
    run(vcmd, d)
    exe = d / "obj" / f"V{top}"
    res = {}
    for b in bin_names:
        try:
            out = run([str(exe), str(WORK / "bins" / f"{b}.bin")], d)
            res[b] = json.loads(out.strip().splitlines()[-1])
        except Exception as e:
            res[b] = {"status": "ERROR", "error": str(e)}
    return res

def run_sby(name, sby_name):
    rdir = WORK / name / "rtl"
    sby_file = rdir / sby_name
    if not sby_file.exists():
        return {"status": "SKIP"}
    out = run(["sby", "-f", sby_name], rdir)
    return {"status": "PASS" if "DONE (PASS" in out else "UNKNOWN"}

def run_yosys_depth(name):
    rdir = WORK / name / "rtl"
    out_and = run(["yosys", "-m", "slang", "-s", "depth_and.ys"], rdir)
    out_lut = run(["yosys", "-m", "slang", "-s", "depth_lut6.ys"], rdir)
    m_and = re.search(r"Longest topological path.*?\(length=(\d+)\)", out_and)
    m_lut = re.search(r"Longest topological path.*?\(length=(\d+)\)", out_lut)
    return {
        "gate2Depth": int(m_and.group(1)) if m_and else -1,
        "lut6Depth": int(m_lut.group(1)) if m_lut else -1,
    }

def safe_get(fut):
    try:
        return fut.result()
    except Exception as e:
        return {"status": "ERROR", "error": str(e)}

results = {"sim": {}, "formal": {}, "depth": {}}
with ThreadPoolExecutor(max_workers=10) as ex:
    f_enh = ex.submit(build_and_run_verilator, "single_enh", "DitDahA1", ["stlf_ordering", "ipc_bench"])
    f_base = ex.submit(build_and_run_verilator, "single_base", "DitDahA1", ["ipc_bench"])
    f_lq1 = ex.submit(build_and_run_verilator, "single_lq1", "DitDahA1", ["stlf_ordering", "ipc_bench"])
    f_pmp = ex.submit(build_and_run_verilator, "pmp_ro_wa", "DitDahA1", ["pmp_ro_wa"])
    f_c4 = ex.submit(build_and_run_verilator, "cluster4", "DitDahA1", ["litmus_4core"])
    f_flsu = ex.submit(run_sby, "formal_lsu", "bmc.sby")
    f_flsu_c = ex.submit(run_sby, "formal_lsu", "cover.sby")
    f_fdc = ex.submit(run_sby, "formal_dcache", "bmc.sby")
    f_fdc_c = ex.submit(run_sby, "formal_dcache", "cover.sby")
    f_fdcm4 = ex.submit(run_sby, "formal_dcache_mshr4", "bmc.sby")
    f_fbe = ex.submit(run_sby, "formal_backend", "bmc.sby")
    f_dlsu = ex.submit(run_yosys_depth, "depth_lsu")
    f_ddc = ex.submit(run_yosys_depth, "depth_dcache")
    f_dic = ex.submit(run_yosys_depth, "depth_icache")

    results["sim"]["single_enh"] = safe_get(f_enh)
    results["sim"]["single_base"] = safe_get(f_base)
    results["sim"]["single_lq1"] = safe_get(f_lq1)
    results["sim"]["pmp_ro_wa"] = safe_get(f_pmp)
    results["sim"]["cluster4"] = safe_get(f_c4)
    results["formal"]["lsu_bmc"] = safe_get(f_flsu)
    results["formal"]["lsu_cover"] = safe_get(f_flsu_c)
    results["formal"]["dcache_bmc"] = safe_get(f_fdc)
    results["formal"]["dcache_cover"] = safe_get(f_fdc_c)
    results["formal"]["dcache_mshr4_bmc"] = safe_get(f_fdcm4)
    results["formal"]["backend_bmc"] = safe_get(f_fbe)
    results["depth"]["lsu"] = safe_get(f_dlsu)
    results["depth"]["dcache"] = safe_get(f_ddc)
    results["depth"]["icache"] = safe_get(f_dic)

print(json.dumps(results, indent=2))
"""


def main() -> int:
    parser = argparse.ArgumentParser()
    parser.add_argument("--work-dir", type=Path, required=True)
    parser.add_argument("--remote-host", type=str, default="")
    parser.add_argument("--remote-dir", type=str, default="")
    parser.add_argument("--remote-gcc-module", type=str, default="")
    parser.add_argument("--remote-gcc-rpath", type=str, default="")
    parser.add_argument("--mem-guard", type=Path, default=None)
    args = parser.parse_args()

    stage_dir = args.work_dir.resolve()
    meta = stage_all(stage_dir)
    (stage_dir / "runner.py").write_text(REMOTE_RUNNER)

    if args.remote_host:
        if not args.remote_dir:
            raise SystemExit("--remote-dir is required with --remote-host")
        rdir = args.remote_dir
        if args.mem_guard and args.mem_guard.exists():
            shutil.copy2(args.mem_guard, stage_dir / "mem_guard.py")
        subprocess.run(
            ["ssh", "-o", "BatchMode=yes", args.remote_host, f"mkdir -p {shlex.quote(rdir)}"],
            check=True,
        )
        subprocess.run(
            ["rsync", "-az", "--delete", f"{stage_dir}/", f"{args.remote_host}:{rdir}/"],
            check=True,
        )
        mod_cmd = f"module load {shlex.quote(args.remote_gcc_module)} && " if args.remote_gcc_module else ""
        guard_prefix = (
            f"python3 {shlex.quote(rdir)}/mem_guard.py --max-rss-gb 32 --min-avail-gb 64 --max-swap-gb 8 -- "
            if (stage_dir / "mem_guard.py").exists()
            else ""
        )
        remote_cmd = (
            f"trap 'rm -rf {shlex.quote(rdir)}' EXIT; "
            f"{mod_cmd}"
            f"{guard_prefix}"
            f"python3 {shlex.quote(rdir)}/runner.py {shlex.quote(rdir)} {shlex.quote(args.remote_gcc_rpath)}"
        )
        p = subprocess.run(
            ["ssh", "-o", "BatchMode=yes", args.remote_host, remote_cmd],
            capture_output=True,
            text=True,
        )
        if p.returncode != 0:
            sys.stderr.write(p.stdout + "\n" + p.stderr + "\n")
            return p.returncode
        # Filter mem_guard trailing summary line if present
        json_lines = [ln for ln in p.stdout.splitlines() if not ln.startswith("[mem_guard]")]
        results = json.loads("\n".join(json_lines))
    else:
        p = subprocess.run(
            [sys.executable, str(stage_dir / "runner.py"), str(stage_dir), ""],
            check=True,
            capture_output=True,
            text=True,
        )
        results = json.loads(p.stdout)

    # Always dump raw results on stderr if any check fails so diagnostics are immediate
    try:
        enh_stlf = results["sim"]["single_enh"]["stlf_ordering"]
        assert enh_stlf["status"] == "PASS", f"STLF/ordering test failed: {enh_stlf}"
        assert enh_stlf["devWrites"] >= 1, "Device MMIO write did not complete"

        enh_ipc = results["sim"]["single_enh"]["ipc_bench"]
        base_ipc = results["sim"]["single_base"]["ipc_bench"]
        assert enh_ipc["status"] == "PASS" and base_ipc["status"] == "PASS"
        assert enh_ipc["w3"] == base_ipc["w3"], f"IPC benchmark checksum mismatch: enh={enh_ipc['w3']} base={base_ipc['w3']}"
        ipc_base = base_ipc["w2"] / max(1, base_ipc["w1"])
        ipc_enh = enh_ipc["w2"] / max(1, enh_ipc["w1"])
        speedup = base_ipc["w1"] / max(1, enh_ipc["w1"])

        lq1_stlf = results["sim"]["single_lq1"]["stlf_ordering"]
        lq1_ipc = results["sim"]["single_lq1"]["ipc_bench"]
        assert lq1_stlf["status"] == "PASS", f"LQ=1 STLF/ordering test failed: {lq1_stlf}"
        assert lq1_ipc["status"] == "PASS" and lq1_ipc["w3"] == base_ipc["w3"], f"LQ=1 IPC failed: {lq1_ipc}"
        assert lq1_ipc["aw"] <= 30 and lq1_ipc["w1"] < base_ipc["w1"], f"LQ=1 SB did not buffer stores: {lq1_ipc}"

        pmp_ro = results["sim"]["pmp_ro_wa"]["pmp_ro_wa"]
        assert pmp_ro["status"] == "PASS" and pmp_ro["w1"] == 2, f"PMP RO write-allocate test failed: {pmp_ro}"

        c4 = results["sim"]["cluster4"]["litmus_4core"]
        assert c4["status"] == "PASS", f"4-core RVWMO litmus failed: {c4}"
        assert c4["w2"] == 128 and c4["w3"] == 64 and c4["w4"] == 64 and c4["w5"] == 64 and c4["w6"] == 32

        for k, v in results["formal"].items():
            assert v["status"] == "PASS", f"Formal check {k} failed: {v}"
        for k, v in results["depth"].items():
            assert 0 < v["gate2Depth"] <= 40, f"2-input gate depth > 40 on {k}: {v}"
            assert 0 < v["lut6Depth"] <= 11, f"LUT6 depth > 11 on {k}: {v}"
    except Exception:
        print(json.dumps(results, indent=2), file=sys.stderr)
        raise

    summary = {
        "stage": meta,
        "stlfOrdering": enh_stlf,
        "singleLq1": {"stlfOrdering": lq1_stlf, "ipcBench": lq1_ipc},
        "pmpRoWriteAllocate": pmp_ro,
        "litmus4Core": c4,
        "ipcBenchmark": {
            "baselineCycles": base_ipc["w1"],
            "baselineInstret": base_ipc["w2"],
            "baselineIpc": round(ipc_base, 4),
            "enhancedCycles": enh_ipc["w1"],
            "enhancedInstret": enh_ipc["w2"],
            "enhancedIpc": round(ipc_enh, 4),
            "cycleSpeedup": round(speedup, 3),
            "checksum": enh_ipc["w3"],
        },
        "formal": results["formal"],
        "logicDepth": results["depth"],
    }
    print(json.dumps(summary, indent=2))
    assert speedup > 1.15, f"Expected meaningful IPC speedup, got {speedup:.3f}x"
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
