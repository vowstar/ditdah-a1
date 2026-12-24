# SPDX-FileCopyrightText: 2026 Huang Rui <vowstar@gmail.com>
# SPDX-License-Identifier: MIT
"""Automated RVV 1.0 differential test suite for all 42 VectorPermMask opcodes."""

from __future__ import annotations

import argparse
from concurrent.futures import ThreadPoolExecutor
import copy
import json
import os
from pathlib import Path
import sys
import tempfile
from time import monotonic
from typing import Any

sys.path.insert(0, str(Path(__file__).resolve().parent))
from dag_runner import worker_limit  # noqa: E402
from simulator_cache import compile_sim, rtl_dv_sources  # noqa: E402
import vector_diff as vd  # noqa: E402


def _resolve_jobs(requested: int | None) -> int:
    if requested is not None:
        if requested < 1:
            raise ValueError("--jobs must be positive")
        return requested
    env_slots = os.environ.get("DITDAH_PARALLEL_SLOTS")
    if env_slots:
        return max(1, int(env_slots))
    return worker_limit(min(6, os.cpu_count() or 1), 2)


def _compile_diff_sim(rtl_dir: Path, build_dir: Path, build_jobs: int) -> tuple[Path, dict[str, Any]]:
    build_dir.mkdir(parents=True, exist_ok=True)
    dv_files, dv_inc = rtl_dv_sources(rtl_dir)
    sv_files = [
        (rtl_dir / name).resolve()
        for name in (rtl_dir / "filelist.f").read_text().splitlines()
        if name.strip() and not name.startswith("ref_")
    ] + dv_files
    with tempfile.TemporaryDirectory() as temp:
        bench = Path(temp)
        wrapper_sv = bench / "dut_diff_top.sv"
        harness_cpp = bench / "diff_harness.cpp"
        meta = vd.generate_sv_wrapper(rtl_dir, wrapper_sv)
        vd.generate_cpp_harness(meta, harness_cpp)
        extra_flags: list[str] = []
        extra_files: list[Path] = []
        if meta["lanes"] > 1:
            vlt = bench / "hier_lanes.sv"
            vlt.write_text(
                '`verilator_config\n'
                'hier_block -module "DitDahA1VectorInt"\n'
                'hier_block -module "DitDahA1VectorFp"\n'
            )
            extra_flags.append("--hierarchical")
            extra_files.append(vlt)
        command = [
            "verilator", "--cc", "--exe", "--build", "-j", str(build_jobs), "-Wno-fatal",
            *extra_flags,
            "--output-split", "20000",
            "-MAKEFLAGS", "OPT_FAST=-O1 OPT_SLOW=-O0 OPT_GLOBAL=-O1",
            f"-I{rtl_dir.resolve()}", *dv_inc,
            "--top-module", "DitDahA1DiffTop",
            "--Mdir", build_dir / "obj",
            *extra_files,
            *sv_files,
            wrapper_sv,
            harness_cpp,
        ]
        binary = compile_sim(command, rtl_dir, bench, build_dir)
    return binary, meta

ALL_42_OPCODES: tuple[str, ...] = (
    # Mask-register logical (8, DIEL)
    "vmand.mm",
    "vmnand.mm",
    "vmandn.mm",
    "vmxor.mm",
    "vmor.mm",
    "vmnor.mm",
    "vmorn.mm",
    "vmxnor.mm",
    # Mask pop, first, set-flag, iota, index (7)
    "vcpop.m",
    "vfirst.m",
    "vmsbf.m",
    "vmsof.m",
    "vmsif.m",
    "viota.m",
    "vid.v",
    # Integer scalar-lane-0 & whole-register moves (6, DIEL)
    "vmv.x.s",
    "vmv.s.x",
    "vmv1r.v",
    "vmv2r.v",
    "vmv4r.v",
    "vmv8r.v",
    # Integer slides (6, DIEL on vs2)
    "vslideup.vx",
    "vslideup.vi",
    "vslidedown.vx",
    "vslidedown.vi",
    "vslide1up.vx",
    "vslide1down.vx",
    # Gather & compress (5; 4 gather DIEL on vs2)
    "vrgather.vv",
    "vrgather.vx",
    "vrgather.vi",
    "vrgatherei16.vv",
    "vcompress.vm",
    # Integer reductions (10)
    "vredsum.vs",
    "vredand.vs",
    "vredor.vs",
    "vredxor.vs",
    "vredminu.vs",
    "vredmin.vs",
    "vredmaxu.vs",
    "vredmax.vs",
    "vwredsumu.vs",
    "vwredsum.vs",
)

DIEL_24_OPCODES: tuple[str, ...] = (
    "vmand.mm",
    "vmnand.mm",
    "vmandn.mm",
    "vmxor.mm",
    "vmor.mm",
    "vmnor.mm",
    "vmorn.mm",
    "vmxnor.mm",
    "vmv.x.s",
    "vmv.s.x",
    "vmv1r.v",
    "vmv2r.v",
    "vmv4r.v",
    "vmv8r.v",
    "vslideup.vx",
    "vslideup.vi",
    "vslidedown.vx",
    "vslidedown.vi",
    "vslide1up.vx",
    "vslide1down.vx",
    "vrgather.vv",
    "vrgather.vx",
    "vrgather.vi",
    "vrgatherei16.vv",
)


def _asm_prologue() -> list[str]:
    return [
        ".section .text.init",
        ".globl _start",
        "_start:",
        "    la t0, trap_handler",
        "    csrw mtvec, t0",
        "    li t0, (1 << 9) | (1 << 13)",
        "    csrs mstatus, t0",
        "    li s0, 0",
    ]


def _asm_epilogue(data_lines: list[str]) -> str:
    body = [
        "pass:",
        "    la t0, tohost",
        "    li t1, 1",
        "    sd t1, 0(t0)",
        "1:  j 1b",
        "fail:",
        "    la t0, tohost",
        "    li t1, 3",
        "    sd t1, 0(t0)",
        "2:  j 2b",
        ".align 4",
        "trap_handler:",
        "    csrr t5, mcause",
        "    mv s0, t5",
        "    csrr t4, mepc",
        "    addi t4, t4, 4",
        "    csrw mepc, t4",
        "    mret",
        ".section .data",
        ".align 4",
    ]
    return "\n".join(body + data_lines) + "\n"


def _emit_byte_symbol(label: str, data: bytes) -> list[str]:
    lines = [".align 4", f"{label}:"]
    for i in range(0, len(data), 16):
        chunk = ", ".join(f"0x{b:02x}" for b in data[i : i + 16])
        lines.append(f"    .byte {chunk}")
    return lines


def _set_vl(lines: list[str], vl: int, sew: int, lmul: str, pol: str = "ta, ma") -> None:
    if 0 <= vl <= 31:
        lines.append(f"    vsetivli t0, {vl}, e{sew}, {lmul}, {pol}")
    else:
        lines.append(f"    li t1, {vl}")
        lines.append(f"    vsetvli t0, t1, e{sew}, {lmul}, {pol}")


def _vlmax(vlen: int, sew: int, lmul: str) -> int:
    num = {"mf8": 1, "mf4": 1, "mf2": 1, "m1": 1, "m2": 2, "m4": 4, "m8": 8}[lmul]
    den = {"mf8": 8, "mf4": 4, "mf2": 2, "m1": 1, "m2": 1, "m4": 1, "m8": 1}[lmul]
    return (vlen * num) // (sew * den)


def _legal_lmuls(sew: int) -> list[str]:
    out = ["m1", "m2", "m4", "m8"]
    if sew <= 32:
        out.insert(0, "mf2")
    if sew <= 16:
        out.insert(0, "mf4")
    if sew == 8:
        out.insert(0, "mf8")
    return out


def _data_buffers(vlen: int) -> tuple[dict[str, bytes], list[str]]:
    vlenb = vlen // 8
    max_bytes = vlenb * 8
    # Deterministic non-trivial byte patterns covering negative/positive/extremes
    pat_a = bytes(((i * 37 + 0x81) & 0xFF) for i in range(max_bytes))
    pat_b = bytes(((i * 53 + 0x29) & 0xFF) for i in range(max_bytes))
    pat_c = bytes(((i * 19 + 0xA5) & 0xFF) for i in range(max_bytes))
    # Extremes for signed/unsigned min/max/sum reductions (8/16/32/64-bit)
    ext_words = [
        0x807F00FF80007FFF,
        0xFFFFFFFF00000001,
        0x7FFFFFFFFFFFFFFF,
        0x8000000000000000,
        0x0000000080000000,
        0x000000007FFFFFFF,
        0xFE01817E00FF01FE,
        0x123456789ABCDEF0,
    ]
    pat_ext = bytearray()
    while len(pat_ext) < max_bytes:
        for w in ext_words:
            pat_ext.extend(w.to_bytes(8, "little"))
            if len(pat_ext) >= max_bytes:
                break
    # Masks covering sparse, alternating, empty, full, high-word bits
    m_alt = bytes([0xA5, 0x5A, 0xC3, 0x3C, 0x99, 0x66, 0x0F, 0xF0] * (vlenb // 8 + 1))[:vlenb]
    m_sparse = bytearray(vlenb)
    m_sparse[0] = 0x20  # bit 5
    if vlenb > 8:
        m_sparse[8] = 0x08  # bit 67 (cross-word/lane)
    m_sparse[-1] = 0x80  # top bit
    m_zero = bytes(vlenb)
    m_ones = bytes([0xFF] * vlenb)
    m_hi_only = bytearray(vlenb)
    m_hi_only[min(vlenb - 1, 9)] = 0x14  # bits 74, 76 (or top byte on VLEN=128)
    # Tail-only bit mask: bit 5 set (masked off by v0 or in tail)
    m_tail = bytearray(vlenb)
    m_tail[0] = 0x40  # bit 6
    m_v0_low = bytearray(vlenb)
    m_v0_low[0] = 0x2B  # bits 0,1,3,5 active; bit 2,4,6,7 inactive
    if vlenb > 8:
        m_v0_low[8] = 0x0D

    bufs = {
        "buf_a": pat_a,
        "buf_b": pat_b,
        "buf_c": pat_c,
        "buf_ext": bytes(pat_ext[:max_bytes]),
        "mask_alt": m_alt,
        "mask_sparse": bytes(m_sparse),
        "mask_zero": m_zero,
        "mask_ones": m_ones,
        "mask_hi": bytes(m_hi_only),
        "mask_tail": bytes(m_tail),
        "mask_v0": bytes(m_v0_low),
    }
    data_lines: list[str] = []
    for lbl, payload in bufs.items():
        data_lines.extend(_emit_byte_symbol(lbl, payload))
    return bufs, data_lines


def build_mask_logic_pop_first_asm(vlen: int) -> str:
    """Case 1: 8 mask-register logical + vcpop.m + vfirst.m (10 opcodes)."""
    vlenb = vlen // 8
    _, data_lines = _data_buffers(vlen)
    lines = _asm_prologue()

    _set_vl(lines, vlenb, 8, "m1")
    lines += [
        "    la a0, mask_alt",
        "    vle8.v v1, (a0)",
        "    la a0, mask_sparse",
        "    vle8.v v2, (a0)",
        "    la a0, mask_zero",
        "    vle8.v v3, (a0)",
        "    la a0, mask_ones",
        "    vle8.v v4, (a0)",
        "    la a0, mask_hi",
        "    vle8.v v5, (a0)",
        "    la a0, mask_v0",
        "    vle8.v v0, (a0)",
        "    la a0, buf_a",
        "    vle8.v v6, (a0)",
    ]

    mask_logic_ops = [
        "vmand.mm", "vmnand.mm", "vmandn.mm", "vmxor.mm",
        "vmor.mm", "vmnor.mm", "vmorn.mm", "vmxnor.mm",
    ]
    vls = sorted({0, 1, 7, 9, 63, 65, vlen - 1, vlen})
    vls = [x for x in vls if x <= vlen]
    for idx, op in enumerate(mask_logic_ops):
        vl = vls[idx % len(vls)]
        _set_vl(lines, vl, 8, "m8")
        lines.append("    vmv1r.v v7, v6")
        lines.append(f"    {op} v7, v1, v2")
    for vl in (0, 1, 13, min(65, vlen), vlen):
        _set_vl(lines, vl, 8, "m8")
        lines += [
            "    vmv1r.v v8, v6",
            "    vmandn.mm v8, v1, v2",
            "    vmorn.mm v8, v8, v2",
            "    vmxor.mm v8, v1, v8",
        ]

    for vl in (0, 1, 5, 13, 64, min(77, vlen), vlen):
        _set_vl(lines, vl, 8, "m8")
        lines += [
            "    vcpop.m t2, v1",
            "    vcpop.m t3, v1, v0.t",
            "    vcpop.m t4, v3",
            "    vfirst.m t2, v1",
            "    vfirst.m t3, v2, v0.t",
            "    vfirst.m t4, v3",
            "    vfirst.m t5, v5",
            "    vfirst.m t6, v5, v0.t",
        ]

    return "\n".join(lines) + "\n" + _asm_epilogue(data_lines)


def build_mask_scan_iota_id_asm(vlen: int) -> str:
    """Case 2: vmsbf.m, vmsof.m, vmsif.m, viota.m, vid.v (5 opcodes)."""
    vlenb = vlen // 8
    _, data_lines = _data_buffers(vlen)
    lines = _asm_prologue()

    _set_vl(lines, vlenb, 8, "m1")
    lines += [
        "    la a0, mask_alt",
        "    vle8.v v1, (a0)",
        "    la a0, mask_sparse",
        "    vle8.v v2, (a0)",
        "    la a0, mask_zero",
        "    vle8.v v3, (a0)",
        "    la a0, mask_ones",
        "    vle8.v v4, (a0)",
        "    la a0, mask_hi",
        "    vle8.v v5, (a0)",
        "    la a0, mask_v0",
        "    vle8.v v0, (a0)",
        "    la a0, buf_a",
        "    vle8.v v6, (a0)",
        "    la a0, mask_tail",
        "    vle8.v v9, (a0)",
    ]

    for vl in (0, 1, 6, 13, min(80, vlen), vlen):
        _set_vl(lines, vl, 8, "m8")
        for src in ("v3", "v4", "v2", "v5", "v9"):
            for op in ("vmsbf.m", "vmsof.m", "vmsif.m"):
                lines.append("    vmv1r.v v10, v6")
                lines.append(f"    {op} v10, {src}")
                lines.append("    vmv1r.v v11, v6")
                lines.append(f"    {op} v11, {src}, v0.t")

    # viota.m and vid.v across SEW={8,16,32,64}, LMUL={mf8..m8}, vl={0,1,mid,VLMAX}
    for sew in (8, 16, 32, 64):
        for lmul in _legal_lmuls(sew):
            vm = _vlmax(vlen, sew, lmul)
            cap = min(vm, 72) if vlen >= 2048 else vm
            test_vls = [0, 1, max(1, cap // 2), cap] if lmul in ("mf8", "m1") else [max(1, cap - 1)]
            for vl in sorted(set(test_vls)):
                _set_vl(lines, vl, sew, lmul, "tu, mu")
                lines += [
                    "    la a0, buf_a",
                    f"    vle{sew}.v v16, (a0)",
                    "    viota.m v16, v1",
                    "    viota.m v16, v2, v0.t",
                    "    vid.v v16",
                    "    vid.v v16, v0.t",
                ]

    return "\n".join(lines) + "\n" + _asm_epilogue(data_lines)


def build_moves_asm(vlen: int) -> str:
    """Case 3: vmv.x.s, vmv.s.x, vmv{1,2,4,8}r.v (6 opcodes)."""
    vlenb = vlen // 8
    _, data_lines = _data_buffers(vlen)
    lines = _asm_prologue()

    _set_vl(lines, min(16, vlenb), 8, "m1")
    lines += [
        "    la a0, buf_ext",
        "    vle8.v v12, (a0)",
        "    la a0, buf_b",
        "    vle8.v v13, (a0)",
    ]
    for sew in (8, 16, 32, 64):
        _set_vl(lines, 1, sew, "m1")
        lines += [
            "    li t2, -125",
            "    vmv.s.x v14, t2",
            "    vmv.x.s a1, v14",
            "    li t2, 0x7f",
            "    vmv.s.x v14, t2",
            "    vmv.x.s a2, v14",
            "    vmv.x.s a3, v12",
            "    vmv.x.s a4, v13",
        ]
        # vl == 0: vmv.x.s MUST execute; vmv.s.x MUST NOT write VRF
        _set_vl(lines, 0, sew, "m1")
        lines += [
            "    vmv.x.s a5, v12",
            "    li t2, 0x55aa55aa55aa55aa",
            "    vmv.s.x v14, t2",
        ]

    _set_vl(lines, vlenb * 8 if vlen <= 512 else 64, 8, "m8")
    lines += [
        "    la a0, buf_a",
        "    vle8.v v8, (a0)",
        "    la a0, buf_b",
        "    vle8.v v16, (a0)",
        "    vsetivli t0, 0, e32, m1, ta, ma",
        "    vmv1r.v v24, v8",
        "    vmv1r.v v24, v24",
        "    vmv2r.v v24, v10",
        "    vmv4r.v v24, v12",
        "    vmv8r.v v24, v8",
        "    vmv8r.v v16, v16",
    ]

    return "\n".join(lines) + "\n" + _asm_epilogue(data_lines)


def build_slides_asm(vlen: int, sews: tuple[int, ...]) -> str:
    """Case 4/5: vslideup.{vx,vi}, vslidedown.{vx,vi}, vslide1up.vx, vslide1down.vx (6 opcodes)."""
    vlenb = vlen // 8
    _, data_lines = _data_buffers(vlen)
    lines = _asm_prologue()

    _set_vl(lines, vlenb, 8, "m1")
    lines += [
        "    la a0, mask_alt",
        "    vle8.v v0, (a0)",
    ]

    for sew in sews:
        lmuls = [m for m in ("mf8", "mf4", "mf2", "m1", "m2", "m4") if m in _legal_lmuls(sew)]
        for lmul in lmuls:
            vm = _vlmax(vlen, sew, lmul)
            cap = min(vm, 72) if vlen >= 2048 else vm
            vls = [0, 1, max(1, cap // 2), cap] if lmul in ("mf8", "m1") else [max(1, cap - 1)]
            for vl in sorted(set(vls)):
                _set_vl(lines, vl, sew, lmul, "ta, ma")
                lines += [
                    "    la a0, buf_a",
                    f"    vle{sew}.v v8, (a0)",
                    "    la a0, buf_b",
                    f"    vle{sew}.v v16, (a0)",
                    "    li t2, 0",
                    "    vslideup.vx v16, v8, t2",
                    "    li t2, 3",
                    "    vslideup.vx v16, v8, t2, v0.t",
                    f"    li t2, {max(1, cap + 5)}",
                    "    vslideup.vx v16, v8, t2",
                    "    li t2, -1",
                    "    vslideup.vx v16, v8, t2",
                    "    vslideup.vi v16, v8, 1",
                    "    vslideup.vi v16, v8, 16",
                    "    li t2, 2",
                    "    vslidedown.vx v16, v8, t2",
                    "    vslidedown.vx v16, v16, t2, v0.t",
                    "    li t2, -1",
                    "    vslidedown.vx v16, v8, t2",
                    "    vslidedown.vi v16, v8, 1",
                    "    vslidedown.vi v16, v8, 17, v0.t",
                    "    li t2, 0x11223344",
                    "    vslide1up.vx v16, v8, t2",
                    "    vslide1up.vx v16, v8, t2, v0.t",
                    "    vslide1down.vx v16, v8, t2",
                    "    vslide1down.vx v16, v16, t2, v0.t",
                ]

    return "\n".join(lines) + "\n" + _asm_epilogue(data_lines)


def build_gather_compress_asm(vlen: int) -> str:
    """Case 6: vrgather.{vv,vx,vi}, vrgatherei16.vv, vcompress.vm (5 opcodes)."""
    vlenb = vlen // 8
    _, data_lines = _data_buffers(vlen)
    lines = _asm_prologue()

    _set_vl(lines, vlenb, 8, "m1")
    lines += [
        "    la a0, mask_alt",
        "    vle8.v v0, (a0)",
        "    la a0, mask_zero",
        "    vle8.v v1, (a0)",
        "    la a0, mask_ones",
        "    vle8.v v2, (a0)",
        "    la a0, mask_sparse",
        "    vle8.v v3, (a0)",
    ]

    for sew in (8, 16, 32, 64):
        lmuls = [m for m in ("mf8", "mf4", "mf2", "m1", "m2", "m4") if m in _legal_lmuls(sew)]
        for lmul in lmuls:
            vm = _vlmax(vlen, sew, lmul)
            cap = min(vm, 68) if vlen >= 2048 else vm
            vls = [0, 1, cap] if lmul == "m1" else [max(1, cap // 2)]
            for vl in sorted(set(vls)):
                _set_vl(lines, vl, sew, lmul, "tu, mu")
                lines += [
                    "    la a0, buf_a",
                    f"    vle{sew}.v v8, (a0)",
                    "    la a0, buf_b",
                    f"    vle{sew}.v v16, (a0)",
                    "    vid.v v24",
                    "    li t2, 2",
                    "    vadd.vx v24, v24, t2",
                    "    vrgather.vv v16, v8, v24",
                    "    vrgather.vv v16, v8, v24, v0.t",
                    f"    li t2, {max(0, vm - 1)}",
                    "    vrgather.vx v16, v8, t2",
                    f"    li t2, {vm}",
                    "    vrgather.vx v16, v8, t2, v0.t",
                    "    li t2, -1",
                    "    vrgather.vx v16, v8, t2",
                    "    vrgather.vi v16, v8, 0",
                    "    vrgather.vi v16, v8, 19, v0.t",
                ]
                emul_num = {"mf8": 1, "mf4": 1, "mf2": 1, "m1": 1, "m2": 2, "m4": 4}[lmul] * 16
                emul_den = {"mf8": 8, "mf4": 4, "mf2": 2, "m1": 1, "m2": 1, "m4": 1}[lmul] * sew
                if emul_num * 8 >= emul_den and emul_num <= 8 * emul_den:
                    lines += [
                        "    vrgatherei16.vv v16, v8, v24",
                        "    vrgatherei16.vv v16, v8, v24, v0.t",
                    ]
                # vcompress.vm with empty, sparse, alternating, and full masks
                lines += [
                    "    vcompress.vm v16, v8, v1",
                    "    vcompress.vm v16, v8, v3",
                    "    vcompress.vm v16, v8, v0",
                    "    vcompress.vm v16, v8, v2",
                ]

    return "\n".join(lines) + "\n" + _asm_epilogue(data_lines)


def build_reductions_and_traps_asm(vlen: int) -> str:
    """Case 7: All 10 integer reductions + illegal/overlap/alignment trap matrix."""
    vlenb = vlen // 8
    _, data_lines = _data_buffers(vlen)
    lines = _asm_prologue()

    _set_vl(lines, vlenb, 8, "m1")
    lines += [
        "    la a0, mask_alt",
        "    vle8.v v0, (a0)",
        "    la a0, mask_zero",
        "    vle8.v v1, (a0)",
        "    la a0, buf_ext",
        "    vle8.v v2, (a0)",
        "    la a0, buf_c",
        "    vle8.v v3, (a0)",
    ]

    single_reds = [
        "vredsum.vs", "vredand.vs", "vredor.vs", "vredxor.vs",
        "vredminu.vs", "vredmin.vs", "vredmaxu.vs", "vredmax.vs",
    ]
    wide_reds = ["vwredsumu.vs", "vwredsum.vs"]

    for sew in (8, 16, 32, 64):
        for lmul in ("mf8", "mf2", "m1", "m2", "m8"):
            if lmul not in _legal_lmuls(sew):
                continue
            vm = _vlmax(vlen, sew, lmul)
            cap = min(vm, 72) if vlen >= 2048 else vm
            test_vls = [0, 1, cap] if lmul == "m1" else [max(1, cap // 2)]
            for vl in sorted(set(test_vls)):
                _set_vl(lines, vl, sew, lmul, "tu, mu")
                lines += [
                    "    la a0, buf_ext",
                    f"    vle{sew}.v v8, (a0)",
                    "    vmv1r.v v4, v3",
                ]
                for op in single_reds:
                    lines.append(f"    {op} v4, v8, v2")
                    if lmul in ("m1", "m2"):
                        lines.append(f"    {op} v4, v8, v2, v0.t")
                if sew < 64:
                    for op in wide_reds:
                        lines.append(f"    {op} v4, v8, v2")
                        if lmul in ("m1", "m8"):
                            lines.append(f"    {op} v4, v8, v2, v0.t")

    # All-masked-off reduction (v0 = 0, vl > 0): MUST write vs1[0] into vd[0]
    _set_vl(lines, vlenb, 8, "m1")
    lines += [
        "    vmv1r.v v5, v0",
        "    vmv1r.v v0, v1",
    ]
    for sew in (8, 16, 32, 64):
        _set_vl(lines, 4, sew, "m2", "tu, mu")
        lines += [
            "    vmv1r.v v6, v3",
            "    vredsum.vs v6, v8, v2, v0.t",
            "    vredmin.vs v6, v8, v2, v0.t",
        ]
        if sew < 64:
            lines.append("    vwredsum.vs v6, v8, v2, v0.t")

    # Allowed overlaps: vd==vs2, vd==vs1, masked vd==v0, unaligned vd/vs1 at m2
    lines += [
        "    vmv1r.v v0, v5",
        "    vsetivli t0, 4, e32, m2, tu, mu",
        "    vredsum.vs v8, v8, v2",
        "    vredxor.vs v7, v8, v7",
        "    vredmaxu.vs v0, v8, v2, v0.t",
        "    vredmin.vs v3, v8, v5",
        "    vwredsum.vs v3, v8, v5",
        # Same-EEW source-source overlap (SEW=16 -> index EEW=16 == data EEW=16) is legal
        "    vsetivli t0, 8, e16, m2, tu, ma",
        "    vid.v v16",
        "    vand.vi v16, v16, 7",
        "    vrgatherei16.vv v8, v16, v16",
        "    vsetivli t0, 4, e32, m2, tu, mu",
        "    la a0, mask_alt",
        "    vle8.v v0, (a0)",
    ]

    # Illegal overlap, alignment, SEW, and vstart!=0 traps
    lines += [
        "    vsetivli t0, 4, e32, m1, ta, ma",
        "    vslideup.vi v8, v8, 1",
        "    vslide1up.vx v8, v8, t0",
        "    vrgather.vv v8, v8, v9",
        "    vrgather.vv v8, v9, v8",
        "    vrgather.vx v8, v8, t0",
        "    vcompress.vm v8, v8, v9",
        "    vcompress.vm v8, v9, v8",
        "    vmsbf.m v8, v8",
        "    vmsbf.m v0, v8, v0.t",
        "    viota.m v8, v8",
        "    viota.m v0, v8, v0.t",
        "    vid.v v0, v0.t",
        "    vsetivli t0, 2, e64, m1, ta, ma",
        "    vwredsum.vs v4, v8, v2",
        "    vwredsumu.vs v4, v8, v2",
        "    vsetivli t0, 8, e8, m8, ta, ma",
        "    vrgatherei16.vv v8, v16, v24",
        "    vmv2r.v v3, v2",
        "    vsetivli t0, 4, e32, m1, ta, ma",
        "    li t1, 1",
        "    csrw vstart, t1",
        "    vmand.mm v8, v9, v10",
        "    csrw vstart, zero",
    ]

    return "\n".join(lines) + "\n" + _asm_epilogue(data_lines)


def run_perm_negative_controls(
    dut_mask: list[dict[str, Any]],
    ref_mask: list[dict[str, Any]],
    dut_red: list[dict[str, Any]],
    ref_red: list[dict[str, Any]],
    vlen: int,
) -> list[str]:
    """Verify differential checker catches VectorPermMask defects."""
    rejected: list[str] = []

    # 1. Corrupt scalar result of vmv.x.s / vcpop.m / vfirst.m
    scalar_idx = next(
        i for i, e in enumerate(dut_mask)
        if not e["trap"] and e["rd_write"] and (e["insn"] & 0x7F) == 0x57 and ((e["insn"] >> 12) & 7) == 2
    )
    m1 = copy.deepcopy(dut_mask)
    m1[scalar_idx]["rd_val"] ^= 1
    try:
        vd.compare_traces(m1, ref_mask, vlen)
    except AssertionError as exc:
        rejected.append(f"neg_perm_scalar_result: {str(exc).splitlines()[0]}")
    else:
        raise RuntimeError("Negative control neg_perm_scalar_result was NOT rejected!")

    # 2. Corrupt VRF bit on a perm/mask write
    vreg_idx = next(
        i for i, e in enumerate(dut_mask)
        if not e["trap"] and e["vregs"] and (e["insn"] & 0x7F) == 0x57
    )
    m2 = copy.deepcopy(dut_mask)
    vr = next(iter(m2[vreg_idx]["vregs"]))
    bs = bytearray.fromhex(m2[vreg_idx]["vregs"][vr])
    bs[0] ^= 0x80
    m2[vreg_idx]["vregs"][vr] = bs.hex()
    try:
        vd.compare_traces(m2, ref_mask, vlen)
    except AssertionError as exc:
        rejected.append(f"neg_perm_vrf_bit_flip: {str(exc).splitlines()[0]}")
    else:
        raise RuntimeError("Negative control neg_perm_vrf_bit_flip was NOT rejected!")

    # 3. Suppress illegal overlap trap
    trap_idx = next(i for i, e in enumerate(dut_red) if e["trap"] and e["cause"] == 2)
    m3 = copy.deepcopy(dut_red)
    m3[trap_idx]["trap"] = False
    try:
        vd.compare_traces(m3, ref_red, vlen)
    except AssertionError as exc:
        rejected.append(f"neg_perm_overlap_trap_suppressed: {str(exc).splitlines()[0]}")
    else:
        raise RuntimeError("Negative control neg_perm_overlap_trap_suppressed was NOT rejected!")

    # 4. VRF updated without VS=Dirty
    m4 = copy.deepcopy(dut_mask)
    m4[vreg_idx]["vs"] = 1
    try:
        vd.compare_traces(m4, ref_mask, vlen)
    except AssertionError as exc:
        rejected.append(f"neg_perm_vs_not_dirty: {str(exc).splitlines()[0]}")
    else:
        raise RuntimeError("Negative control neg_perm_vs_not_dirty was NOT rejected!")

    for line in rejected:
        print(f"  [NEG PASS] {line}")
    return rejected


def lint_2048_2048(rtl_root: Path, base_config: Path) -> None:
    """Generate VLEN=2048/DLEN=2048 RTL and pass Verilator lint."""
    vd.build_trace_rtl(rtl_root, base_config, [("2048_2048", 2048, 2048, 512)])
    rtl_dir = rtl_root / "rtl_2048_2048"
    sv_files = [
        str((rtl_dir / name).resolve())
        for name in (rtl_dir / "filelist.f").read_text().splitlines()
        if name.strip() and not name.startswith("ref_")
    ]
    vd.run_cmd(
        [
            "verilator",
            "--lint-only",
            "-Wno-fatal",
            f"-I{rtl_dir.resolve()}",
            "--top-module",
            "DitDahA1",
            *sv_files,
        ],
        timeout=300,
    )
    print("[LINT PASS] VLEN=2048/DLEN=2048 (32 lanes) DitDahA1 Verilator lint clean")


def _build_perm_cases(vlen: int) -> list[tuple[str, str]]:
    return [
        ("perm_mask_logic", build_mask_logic_pop_first_asm(vlen)),
        ("perm_mask_scan", build_mask_scan_iota_id_asm(vlen)),
        ("perm_moves", build_moves_asm(vlen)),
        ("perm_slides_8_16", build_slides_asm(vlen, (8, 16))),
        ("perm_slides_32_64", build_slides_asm(vlen, (32, 64))),
        ("perm_gather_compress", build_gather_compress_asm(vlen)),
        ("perm_red_traps", build_reductions_and_traps_asm(vlen)),
    ]


def _run_perm_case(
    profile_name: str,
    cname: str,
    asm_src: str,
    sim_bin: Path,
    meta: dict[str, Any],
    work_dir: Path,
    run_sail: bool,
    keep_traces: bool,
) -> tuple[dict[str, Any], tuple[list[dict[str, Any]], list[dict[str, Any]]] | None]:
    t_case = monotonic()
    vlen = meta["vlen"]
    dlen = meta["dlen"]
    cdir = work_dir / cname
    timing: dict[str, float] = {}

    t0 = monotonic()
    elf_path, bin_path = vd.assemble_elf(asm_src, cdir / "elf", name=cname)
    timing["assemble"] = round(monotonic() - t0, 3)

    t0 = monotonic()
    dut_ev = vd.run_dut_trace(sim_bin, bin_path, cdir / f"{cname}_dut.jsonl", max_cycles=1500000)
    timing["sim"] = round(monotonic() - t0, 3)

    t0 = monotonic()
    ref_ev = vd.run_spike_trace(elf_path, vlen, cdir / f"{cname}_spike.log")
    timing["spike"] = round(monotonic() - t0, 3)

    t0 = monotonic()
    stats = vd.compare_traces(dut_ev, ref_ev, vlen)
    timing["diff_check"] = round(monotonic() - t0, 3)

    if run_sail:
        t0 = monotonic()
        vd.run_sail_check(elf_path, vlen, cdir / "sail", expected_final_vrf=stats["final_vrf"])
        timing["sail"] = round(monotonic() - t0, 3)

    sec = round(monotonic() - t_case, 3)
    print(
        f"[PERM DIFF PASS] {profile_name}/{cname} VLEN={vlen}/DLEN={dlen}: "
        f"commits={stats['commits']} vreg_updates={stats['vreg_updates']} "
        f"(Spike+{'Sail' if run_sail else 'no-Sail'}, {sec:.2f}s)"
    )
    rec = {
        "commits": stats["commits"],
        "vreg_updates": stats["vreg_updates"],
        "seconds": sec,
        "timing": timing,
    }
    return rec, ((dut_ev, ref_ev) if keep_traces else None)


def run_profile(
    profile_name: str,
    rtl_dir: Path,
    work_dir: Path,
    run_sail: bool = True,
    run_negatives: bool = False,
    jobs: int = 1,
) -> dict[str, Any]:
    t_prof = monotonic()
    t0 = monotonic()
    sim_bin, meta = _compile_diff_sim(rtl_dir, work_dir / "sim", min(4, max(1, jobs)))
    compile_sec = round(monotonic() - t0, 3)
    vlen = meta["vlen"]
    dlen = meta["dlen"]
    cases = _build_perm_cases(vlen)
    priority = {
        "perm_mask_scan": 0, "perm_slides_8_16": 1, "perm_gather_compress": 2,
        "perm_red_traps": 3, "perm_moves": 4,
    }
    ordered = sorted(cases, key=lambda item: priority.get(item[0], 10))
    saved_traces: dict[str, tuple[list[dict[str, Any]], list[dict[str, Any]]]] = {}
    case_out: dict[str, dict[str, Any]] = {}
    with ThreadPoolExecutor(max_workers=max(1, min(jobs, len(ordered)))) as pool:
        futs = {
            pool.submit(
                _run_perm_case, profile_name, cname, asm_src, sim_bin, meta, work_dir,
                run_sail, run_negatives and cname in ("perm_mask_logic", "perm_red_traps"),
            ): cname
            for cname, asm_src in ordered
        }
        for fut, cname in futs.items():
            rec, traces = fut.result()
            case_out[cname] = rec
            if traces is not None:
                saved_traces[cname] = traces

    summary: dict[str, Any] = {
        "vlen": vlen,
        "dlen": dlen,
        "compile_seconds": compile_sec,
        "cases": {cname: case_out[cname] for cname, _ in cases},
    }
    if run_negatives:
        t0 = monotonic()
        summary["negatives"] = run_perm_negative_controls(
            saved_traces["perm_mask_logic"][0],
            saved_traces["perm_mask_logic"][1],
            saved_traces["perm_red_traps"][0],
            saved_traces["perm_red_traps"][1],
            vlen,
        )
        summary["negatives_seconds"] = round(monotonic() - t0, 3)
    summary["seconds"] = round(monotonic() - t_prof, 3)
    return summary


def main() -> None:
    parser = argparse.ArgumentParser()
    parser.add_argument("--output", type=Path, default=Path("result/vector-perm"))
    parser.add_argument("--rtl-root", type=Path, default=None)
    parser.add_argument("--base-config", type=Path, default=Path("software/platform.json"))
    parser.add_argument(
        "--profiles",
        nargs="+",
        default=["128_64", "512_512", "2048_512"],
        choices=["128_64", "512_512", "2048_512"],
    )
    parser.add_argument("--lint-2048", action="store_true")
    parser.add_argument("--skip-sail", action="store_true")
    parser.add_argument("--jobs", type=int, default=None)
    args = parser.parse_args()

    workers = _resolve_jobs(args.jobs)
    build_jobs = min(4, workers)

    profile_map = {
        "128_64": ("128_64", 128, 64, 64),
        "512_512": ("512_512", 512, 512, 256),
        "2048_512": ("2048_512", 2048, 512, 256),
    }
    selected = [profile_map[p] for p in args.profiles]

    # Verify inventory covers all 42 opcodes
    assert len(ALL_42_OPCODES) == 42 and len(set(ALL_42_OPCODES)) == 42
    assert len(DIEL_24_OPCODES) == 24 and set(DIEL_24_OPCODES).issubset(set(ALL_42_OPCODES))

    rtl_root = args.rtl_root
    if rtl_root is None:
        rtl_root = args.output / "rtl"
        with ThreadPoolExecutor(max_workers=min(workers, len(selected))) as pool:
            list(pool.map(lambda p: vd.build_trace_rtl(rtl_root, args.base_config, [p]), selected))

    compiled: dict[str, tuple[Path, dict[str, Any], float, list[tuple[str, str]]]] = {}
    for pname, _, _, _ in selected:
        t0 = monotonic()
        sim_bin, meta = _compile_diff_sim(rtl_root / f"rtl_{pname}", args.output / f"run_{pname}" / "sim", build_jobs)
        compiled[pname] = (sim_bin, meta, round(monotonic() - t0, 3), _build_perm_cases(meta["vlen"]))

    priority = {
        "perm_mask_scan": 0, "perm_slides_8_16": 1, "perm_gather_compress": 2,
        "perm_red_traps": 3, "perm_moves": 4,
    }
    tasks: list[tuple[int, str, str, str, bool]] = []
    for pname, _, _, _ in selected:
        _, meta, _, cases = compiled[pname]
        prof_w = 0 if meta["vlen"] >= 512 else 100
        for cname, asm_src in cases:
            keep = (pname == "512_512") and cname in ("perm_mask_logic", "perm_red_traps")
            tasks.append((prof_w + priority.get(cname, 10), pname, cname, asm_src, keep))
    tasks.sort(key=lambda item: item[0])

    case_out: dict[tuple[str, str], dict[str, Any]] = {}
    saved_traces: dict[tuple[str, str], tuple[list[dict[str, Any]], list[dict[str, Any]]]] = {}
    t_exec = monotonic()
    with ThreadPoolExecutor(max_workers=min(workers, len(tasks) + (1 if args.lint_2048 else 0))) as pool:
        lint_fut = pool.submit(lint_2048_2048, args.output / "rtl_lint", args.base_config) if args.lint_2048 else None
        futs = {
            pool.submit(
                _run_perm_case,
                pname, cname, asm_src, compiled[pname][0], compiled[pname][1],
                args.output / f"run_{pname}", not args.skip_sail, keep,
            ): (pname, cname)
            for _, pname, cname, asm_src, keep in tasks
        }
        for fut, key in futs.items():
            rec, traces = fut.result()
            case_out[key] = rec
            if traces is not None:
                saved_traces[key] = traces
        if lint_fut is not None:
            lint_fut.result()
    exec_sec = round(monotonic() - t_exec, 3)

    results: dict[str, Any] = {}
    for pname, _, _, _ in selected:
        _, meta, compile_sec, cases = compiled[pname]
        ordered_cases = {cname: case_out[(pname, cname)] for cname, _ in cases}
        prof_summary: dict[str, Any] = {
            "vlen": meta["vlen"],
            "dlen": meta["dlen"],
            "compile_seconds": compile_sec,
            "wall_exec_seconds": exec_sec,
            "cases": ordered_cases,
        }
        if pname == "512_512":
            t0 = monotonic()
            prof_summary["negatives"] = run_perm_negative_controls(
                saved_traces[("512_512", "perm_mask_logic")][0],
                saved_traces[("512_512", "perm_mask_logic")][1],
                saved_traces[("512_512", "perm_red_traps")][0],
                saved_traces[("512_512", "perm_red_traps")][1],
                meta["vlen"],
            )
            prof_summary["negatives_seconds"] = round(monotonic() - t0, 3)
        prof_summary["seconds"] = round(compile_sec + sum(c["seconds"] for c in ordered_cases.values()), 3)
        results[pname] = prof_summary

    args.output.mkdir(parents=True, exist_ok=True)
    (args.output / "summary.json").write_text(json.dumps(results, indent=2) + "\n")
    print(f"ALL_VECTOR_PERM_TESTS_PASS ({len(ALL_42_OPCODES)}/42 opcodes)")


if __name__ == "__main__":
    main()
