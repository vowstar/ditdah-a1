#!/usr/bin/env python3
# SPDX-FileCopyrightText: 2026 Huang Rui <vowstar@gmail.com>
# SPDX-License-Identifier: MIT
"""End-to-end verification for external CHI-E 3-mode export and optional external AXI5 L1 subset."""

from __future__ import annotations

import json
import os
from pathlib import Path
import shutil
import subprocess
import sys

import pytest

REPO_ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(REPO_ROOT / "formal" / "chi_link"))
sys.path.insert(0, str(REPO_ROOT / "formal" / "chi_axi5"))
sys.path.insert(0, str(REPO_ROOT / "test"))

from chi_link_sby import elaborate_zaozi_unit, verilator_lint_rtl  # noqa: E402
from chi_axi5_sby import DEFAULT_SNF_AXI5_PARAM, pure_rtl_param, run_chi_axi5_sby  # noqa: E402
from test_chi_e_rni_snf import CHI_CODEC_CPP  # noqa: E402
from test_chi_e_system import _assemble_rv64, _build_ditdah_a1_rtl  # noqa: E402


def _run_chi_ext_main(args: list[str], *, check: bool = True) -> subprocess.CompletedProcess[str]:
    env = dict(
        os.environ,
        DITDAH_A1_SOURCE=str((REPO_ROOT / "ditdah_a1/src").resolve()),
        DITDAH_A1_GENERATOR="DitDahA1ChiExtAxi5Main",
    )
    return subprocess.run(
        ["elaborate-ditdah-a1", *args],
        cwd=REPO_ROOT,
        env=env,
        capture_output=True,
        text=True,
        check=check,
    )


def _lower_syntheke_sv(mode: str, top: str, out_dir: Path) -> Path:
    out_dir = out_dir.resolve()
    out_dir.mkdir(parents=True, exist_ok=True)
    _run_chi_ext_main(["--mode", mode, "--elaborate", "--output", str(out_dir)])
    mlirs = sorted(str(p) for p in (out_dir / "mlirbc").rglob("*.mlirbc"))
    assert mlirs, f"No .mlirbc emitted for {mode}"
    linked = out_dir / f"{top}.linked.mlirbc"
    subprocess.run(
        ["firld", *mlirs, "--base-circuit", top, "--no-mangle", "--emit-bytecode", "-o", str(linked)],
        check=True,
    )
    sv_dir = out_dir / "sv"
    if sv_dir.exists():
        shutil.rmtree(sv_dir)
    sv_dir.mkdir(parents=True)
    subprocess.run(
        [
            "firtool",
            str(linked),
            "--split-verilog",
            "-disable-all-randomization",
            "--lowering-options=noAlwaysComb,disallowLocalVariables,locationInfoStyle=none",
            "-o",
            str(sv_dir),
        ],
        check=True,
    )
    for p in list(sv_dir.iterdir()):
        if p.is_file() and (p.name.startswith(("layers-", "ref_")) or p.name.endswith("_DV.sv") or "_Formal" in p.name):
            p.unlink()
    sv_files = sorted(p.name for p in sv_dir.glob("*.sv"))
    assert f"{top}.sv" in sv_files, f"Expected {top}.sv in {sv_files}"
    (sv_dir / "filelist.f").write_text("\n".join(sv_files) + "\n")
    return sv_dir


def _compile_and_run_verilator(
    sv_dir: Path,
    top: str,
    cpp_source: str,
    build_dir: Path,
    *,
    allow_unused: bool = True,
) -> str:
    if build_dir.exists():
        shutil.rmtree(build_dir)
    build_dir.mkdir(parents=True)
    cpp_path = build_dir / "sim_main.cpp"
    cpp_path.write_text(cpp_source)
    obj_dir = build_dir / "obj_dir"
    sv_files = [
        str(p)
        for p in sorted(sv_dir.glob("*.sv"))
        if not p.name.endswith("_DV.sv") and not p.name.startswith("ref_")
    ]
    jobs = str(min(8, os.cpu_count() or 4))
    cmd = [
        "verilator",
        "--cc",
        "--exe",
        "--build",
        "-j",
        jobs,
        "--build-jobs",
        jobs,
        "--top-module",
        top,
        "-Wno-fatal",
        "--x-assign",
        "fast",
        "--x-initial",
        "fast",
        "--noassert",
        "-O1",
        "-CFLAGS",
        "-O1 -std=c++17",
        "--Mdir",
        str(obj_dir),
    ]
    if allow_unused:
        cmd.append("-Wno-UNUSEDSIGNAL")
    cmd += [*sv_files, str(cpp_path)]
    subprocess.run(cmd, check=True)
    proc = subprocess.run([str(obj_dir / f"V{top}")], capture_output=True, text=True)
    if proc.returncode != 0:
        raise AssertionError(
            f"V{top} exited with {proc.returncode}\nSTDOUT:\n{proc.stdout}\nSTDERR:\n{proc.stderr}"
        )
    return proc.stdout


# -----------------------------------------------------------------------------
# 1. Syntheke Axi5Protocol & External ChiLinkProtocol Positive + Negative Tests
# -----------------------------------------------------------------------------


def test_axi5_protocol_negotiation_and_negative_controls(tmp_path: Path) -> None:
    # AXI4-compatible wire degradation when all 3 AXI5 flags are false
    res_deg = _run_chi_ext_main(["--mode", "axi4-degrade"])
    assert "PASS axi4-degrade" in res_deg.stdout

    # Positive full AXI5 L1 negotiation
    out_dir = tmp_path / "axi5_pos"
    res_pos = _run_chi_ext_main(["--mode", "axi5-protocol", "--output", str(out_dir)])
    assert "Negotiated axi5-protocol" in res_pos.stdout
    spec = json.loads((out_dir / "syntheke_spec.json").read_text())
    assert spec["mode"] == "axi5-protocol"

    # Negative controls: every protocol violation must fail elaboration/negotiation
    for neg, expected_substr in [
        ("atomic-mismatch", "atomic transactions"),
        ("wakeup-mismatch", "AWAKEUP"),
        ("poison-mismatch", "poison"),
        ("shape-atomic-mismatch", "AWATOP shape mismatch"),
        ("shape-poison-mismatch", "POISON shape mismatch"),
        ("no-mca", "multi-copy atomicity"),
        ("slave-atomic-no-shape", "without AWATOP enabled in Shape"),
        ("slave-wakeup-no-shape", "without wakeup enabled in Shape"),
        ("slave-poison-no-shape", "without WPOISON/RPOISON enabled in Shape"),
        ("slave-poison-master-no", "data poison capability mismatch"),
        ("slave-wakeup-master-no", "master does not drive AWAKEUP"),
        ("clock-mismatch", "clock domain mismatch"),
    ]:
        proc = _run_chi_ext_main(
            ["--mode", "axi5-protocol", "--negative-test", neg, "--output", str(tmp_path / f"neg_{neg}")],
            check=False,
        )
        assert proc.returncode != 0, f"Expected negative test {neg} to fail"
        combined = proc.stdout + proc.stderr
        assert expected_substr in combined, f"Expected '{expected_substr}' in output for {neg}, got:\n{combined}"


def test_chi_ext_syntheke_boundaries_and_negative_controls(tmp_path: Path) -> None:
    # Positive dual-cluster (Crossbar & Ring) and ext-snf negotiation
    for mode in ("dual-cluster", "dual-cluster-ring", "ext-snf"):
        out_dir = tmp_path / f"syn_{mode}"
        res = _run_chi_ext_main(["--mode", mode, "--output", str(out_dir)])
        assert f"Negotiated {mode}" in res.stdout
        spec = json.loads((out_dir / "syntheke_spec.json").read_text())
        assert spec["mode"] == mode

    # Negative controls on external CHI-E boundary
    for neg, expected_substr in [
        ("duplicate-node-id", "duplicate CHI nodeId"),
        ("data-bits-mismatch", "dataBits mismatch"),
        ("sam-overlap", "overlapping CHI SAM ranges"),
        ("clock-mismatch", "clock domain mismatch"),
    ]:
        proc = _run_chi_ext_main(
            ["--mode", "dual-cluster", "--negative-test", neg, "--output", str(tmp_path / f"chi_neg_{neg}")],
            check=False,
        )
        assert proc.returncode != 0, f"Expected CHI negative test {neg} to fail"
        combined = proc.stdout + proc.stderr
        assert expected_substr in combined, f"Expected '{expected_substr}' in output for {neg}, got:\n{combined}"


# -----------------------------------------------------------------------------
# 2. Verilator Cycle-Accurate AXI5 L1 SN-F Bridge Tests (AWATOP, AWAKEUP, POISON)
# -----------------------------------------------------------------------------


def _snf_axi5_sim_cpp(axi_data_bits: int) -> str:
    axi_bytes = axi_data_bits // 8
    axi_size_log = axi_bytes.bit_length() - 1
    poison_bits = (axi_data_bits + 63) // 64
    if axi_data_bits == 64:
        wdata_read = """
        uint8_t beat_bytes[8];
        uint64_t wd = dut.axi5_w_bits_data;
        std::memcpy(beat_bytes, &wd, 8);
"""
        rdata_write = """
        uint64_t rd = 0;
        std::memcpy(&rd, rbeat_bytes, 8);
        dut.axi5_r_bits_data = rd;
"""
    else:
        wdata_read = """
        uint8_t beat_bytes[16];
        for (int wi = 0; wi < 4; ++wi) std::memcpy(&beat_bytes[wi * 4], &dut.axi5_w_bits_data[wi], 4);
"""
        rdata_write = """
        for (int wi = 0; wi < 4; ++wi) std::memcpy(&dut.axi5_r_bits_data[wi], &rbeat_bytes[wi * 4], 4);
"""

    return (
        '#include "VDitDahA1ChiSnfAxiBridge.h"\n'
        + CHI_CODEC_CPP
        + f"""
static constexpr int AXI_BYTES = {axi_bytes};
static constexpr int AXI_SIZE_LOG = {axi_size_log};
static constexpr int POISON_BITS = {poison_bits};

struct Axi5Subordinate {{
  std::vector<uint8_t> mem;
  uint64_t ram_base = 0x10000ULL;
  bool force_rpoison = false;
  bool force_rresp_slverr = false;
  int atomic_resp_mode = 0; // 0: B then R, 1: R then B, 2: same cycle B+R, 3: R before WLAST (when multi-beat)

  struct ActiveWr {{
    uint8_t id, len, size, burst, atop, beat;
    uint64_t addr;
    std::vector<std::array<uint8_t, 16>> beats;
    std::vector<uint32_t> strbs;
    std::vector<uint8_t> poisons;
    bool early_r_queued = false;
  }};
  struct PendingB {{ uint8_t id; uint8_t resp; int delay; }};
  struct PendingR {{ uint8_t id; uint8_t resp; uint8_t poison; bool last; int delay; std::array<uint8_t, 16> data; }};

  std::deque<ActiveWr> wr_q;
  std::deque<PendingB> b_q;
  std::deque<PendingR> r_q;
  std::vector<uint8_t> seen_wpoisons;
  uint32_t active_ar_mask = 0;
  uint32_t active_aw_mask = 0;
  uint32_t active_atomic_mask = 0;
  std::array<bool, 16> atomic_b_done{{}};
  std::array<bool, 16> atomic_r_done{{}};
  std::array<bool, 16> atomic_has_r{{}};
  uint64_t total_atomics = 0;
  uint64_t total_wpoison_nonzero = 0;

  Axi5Subordinate() : mem(65536, 0) {{}}

  uint64_t read_le(uint64_t addr, int nbytes) {{
    uint64_t off = addr - ram_base;
    uint64_t v = 0;
    for (int i = 0; i < nbytes; ++i) v |= (uint64_t(mem[off + i]) << (8 * i));
    return v;
  }}
  void write_le(uint64_t addr, int nbytes, uint64_t v) {{
    uint64_t off = addr - ram_base;
    for (int i = 0; i < nbytes; ++i) mem[off + i] = uint8_t((v >> (8 * i)) & 0xffu);
  }}
  static int64_t sext(uint64_t v, int nbytes) {{
    int bits = nbytes * 8;
    if (bits == 64) return static_cast<int64_t>(v);
    uint64_t sign = 1ULL << (bits - 1);
    return static_cast<int64_t>((v ^ sign) - sign);
  }}
  static uint64_t mask_n(uint64_t v, int nbytes) {{
    return (nbytes == 8) ? v : (v & ((1ULL << (nbytes * 8)) - 1ULL));
  }}

  void queue_atomic_r(uint8_t id, uint64_t addr, int r_bytes, int delay) {{
    int beats = (r_bytes + AXI_BYTES - 1) / AXI_BYTES;
    if (beats < 1) beats = 1;
    uint64_t start_beat_addr = addr & ~uint64_t(AXI_BYTES - 1);
    for (int b = 0; b < beats; ++b) {{
      PendingR pr{{}};
      pr.id = id;
      pr.resp = force_rresp_slverr ? 2 : 0;
      pr.poison = force_rpoison ? uint8_t((1u << POISON_BITS) - 1u) : 0;
      pr.last = (b == beats - 1);
      pr.delay = delay + b;
      uint64_t ba = start_beat_addr + uint64_t(b) * AXI_BYTES;
      for (int i = 0; i < AXI_BYTES; ++i) pr.data[i] = mem[ba - ram_base + i];
      r_q.push_back(pr);
    }}
  }}

  void execute_write_or_atomic(const ActiveWr& w) {{
    int beat_bytes = 1 << w.size;
    int total_bytes = (int(w.len) + 1) * beat_bytes;
    if (w.atop == 0) {{
      for (size_t k = 0; k < w.beats.size(); ++k) {{
        uint64_t ba = (w.addr & ~uint64_t(AXI_BYTES - 1)) + k * AXI_BYTES;
        for (int i = 0; i < AXI_BYTES; ++i) {{
          if ((w.strbs[k] >> i) & 1u) mem[ba - ram_base + i] = w.beats[k][i];
        }}
      }}
      b_q.push_back({{w.id, 0, 1}});
      return;
    }}
    total_atomics++;
    bool is_store = (w.atop >= 0x10 && w.atop <= 0x17);
    bool is_load  = (w.atop >= 0x20 && w.atop <= 0x27);
    bool is_swap  = (w.atop == 0x30);
    bool is_cmp   = (w.atop == 0x31);
    assert(is_store || is_load || is_swap || is_cmp);

    if (is_store || is_load || is_swap) {{
      assert(w.len == 0 && w.burst == 1 && total_bytes <= 8);
      assert((w.addr & uint64_t(total_bytes - 1)) == 0);
      uint32_t lane = uint32_t(w.addr & uint64_t(AXI_BYTES - 1));
      uint32_t exp_strb = ((1u << total_bytes) - 1u) << lane;
      assert(w.strbs[0] == exp_strb);
      uint64_t operand = 0;
      for (int i = 0; i < total_bytes; ++i) operand |= uint64_t(w.beats[0][lane + i]) << (8 * i);
      uint64_t oldv = read_le(w.addr, total_bytes);
      uint64_t newv = oldv;
      if (is_swap) {{
        newv = operand;
      }} else {{
        uint8_t subop = w.atop & 0x7u;
        switch (subop) {{
          case 0: newv = oldv + operand; break;
          case 1: newv = oldv & ~operand; break;
          case 2: newv = oldv ^ operand; break;
          case 3: newv = oldv | operand; break;
          case 4: newv = (sext(oldv, total_bytes) > sext(operand, total_bytes)) ? oldv : operand; break;
          case 5: newv = (sext(oldv, total_bytes) < sext(operand, total_bytes)) ? oldv : operand; break;
          case 6: newv = (oldv > operand) ? oldv : operand; break;
          case 7: newv = (oldv < operand) ? oldv : operand; break;
        }}
      }}
      if (is_load || is_swap) {{
        int b_delay = (atomic_resp_mode == 1) ? 3 : 1;
        int r_delay = (atomic_resp_mode == 0) ? 3 : 1;
        if (!w.early_r_queued) queue_atomic_r(w.id, w.addr, total_bytes, r_delay);
        b_q.push_back({{w.id, 0, b_delay}});
      }} else {{
        b_q.push_back({{w.id, 0, 1}});
      }}
      write_le(w.addr, total_bytes, mask_n(newv, total_bytes));
      return;
    }}

    // AtomicCompare (0x31) per ARM IHI 0022H.c / L sec. E1.1.3 & E1.3.1:
    // - total_bytes <= AXI_BYTES: single-beat (AWLEN == 0, AWSIZE == log2(total_bytes)), INCR (lower) or WRAP (upper)
    // - total_bytes >  AXI_BYTES: full-bus multi-beat (AWSIZE == AXI_SIZE_LOG, AWLEN == total_bytes/AXI_BYTES - 1)
    assert(total_bytes == 2 || total_bytes == 4 || total_bytes == 8 || total_bytes == 16 || total_bytes == 32);
    int half = total_bytes / 2;
    assert((w.addr & uint64_t(half - 1)) == 0);
    bool is_upper = ((w.addr & uint64_t(total_bytes - 1)) != 0);
    assert(w.burst == (is_upper ? 2 : 1));
    if (total_bytes <= AXI_BYTES) {{
      assert(w.len == 0 && beat_bytes == total_bytes);
    }} else {{
      assert(w.size == AXI_SIZE_LOG && int(w.len) == (total_bytes / AXI_BYTES) - 1);
    }}
    // Reconstruct compare and swap buffers from exact AXI5 single-beat or INCR/WRAP multi-beat sequence
    uint8_t cmp_buf[16]{{}}, swp_buf[16]{{}};
    uint64_t block_base = w.addr & ~uint64_t(total_bytes - 1);
    if (w.len == 0) {{
      uint32_t lane = uint32_t(block_base & uint64_t(AXI_BYTES - 1));
      uint32_t exp_strb = ((total_bytes == AXI_BYTES) ? ((1u << AXI_BYTES) - 1u) : (((1u << total_bytes) - 1u) << lane));
      assert(w.strbs[0] == exp_strb);
      for (int i = 0; i < total_bytes; ++i) {{
        uint64_t byte_addr = block_base + i;
        bool in_cmp = (byte_addr >= w.addr) && (byte_addr < w.addr + uint64_t(half));
        if (in_cmp) {{
          cmp_buf[byte_addr - w.addr] = w.beats[0][lane + i];
        }} else {{
          uint64_t swp_base = is_upper ? (w.addr - uint64_t(half)) : (w.addr + uint64_t(half));
          swp_buf[byte_addr - swp_base] = w.beats[0][lane + i];
        }}
      }}
    }} else {{
      for (size_t k = 0; k < w.beats.size(); ++k) {{
        uint64_t raw_a = w.addr + k * uint64_t(beat_bytes);
        uint64_t ba = is_upper ? (block_base | (raw_a & uint64_t(total_bytes - 1))) : raw_a;
        uint32_t lane = uint32_t(ba & uint64_t(AXI_BYTES - 1));
        uint32_t exp_strb = (1u << AXI_BYTES) - 1u;
        assert(w.strbs[k] == exp_strb);
        for (int i = 0; i < beat_bytes; ++i) {{
          uint64_t byte_addr = ba + i;
          bool in_cmp = (byte_addr >= w.addr) && (byte_addr < w.addr + uint64_t(half));
          if (in_cmp) {{
            cmp_buf[byte_addr - w.addr] = w.beats[k][lane + i];
          }} else {{
            uint64_t swp_base = is_upper ? (w.addr - uint64_t(half)) : (w.addr + uint64_t(half));
            swp_buf[byte_addr - swp_base] = w.beats[k][lane + i];
          }}
        }}
      }}
    }}
    // Queue R with original memory contents at w.addr (half bytes) BEFORE updating memory
    int b_delay = (atomic_resp_mode == 1) ? 3 : 1;
    int r_delay = (atomic_resp_mode == 0) ? 3 : 1;
    if (!w.early_r_queued) queue_atomic_r(w.id, w.addr, half, r_delay);
    b_q.push_back({{w.id, 0, b_delay}});
    // Compare & conditional swap
    bool eq = true;
    for (int i = 0; i < half; ++i) {{
      if (mem[w.addr - ram_base + i] != cmp_buf[i]) eq = false;
    }}
    if (eq) {{
      for (int i = 0; i < half; ++i) mem[w.addr - ram_base + i] = swp_buf[i];
    }}
  }}
}};

struct SnfAxi5Harness {{
  VDitDahA1ChiSnfAxiBridge dut;
  Axi5Subordinate sub;
  uint64_t cyc = 0;
  int peerReqCred = 0, peerDatCred = 0;
  int myRspCred = 0, myDatCred = 0;
  bool prevAwakeup = false;
  bool prevArStall = false, prevAwStall = false, prevWStall = false;
  bool sawAwakeupRise = false, sawAwakeupFall = false;
  std::deque<RspFields> rxRsps;
  std::deque<DatFields> rxDats;
  std::deque<ReqFields> txReqQ;
  std::deque<DatFields> txDatQ;

  void reset() {{
    std::memset(&dut.chi_txReq_flit, 0, sizeof(dut.chi_txReq_flit));
    std::memset(&dut.chi_txDat_flit, 0, sizeof(dut.chi_txDat_flit));
    dut.reset_reset = 1;
    dut.txEnable = 1;
    dut.chi_txSActive = 0;
    dut.chi_txLinkActiveReq = 0;
    dut.chi_rxLinkActiveAck = 0;
    dut.chi_txReq_flitPend = 0;
    dut.chi_txReq_flitV = 0;
    dut.chi_txDat_flitPend = 0;
    dut.chi_txDat_flitV = 0;
    dut.chi_rxRsp_lcrdv = 0;
    dut.chi_rxDat_lcrdv = 0;
    dut.axi5_ar_ready = 1;
    dut.axi5_aw_ready = 1;
    dut.axi5_w_ready = 1;
    dut.axi5_r_valid = 0;
    dut.axi5_b_valid = 0;
    dut.axi5_r_bits_poison = 0;
    for (int i = 0; i < 6; ++i) {{ dut.clock_clock = 0; dut.eval(); dut.clock_clock = 1; dut.eval(); }}
    dut.reset_reset = 0;
    prevAwakeup = false;
  }}

  void step(bool inject_stall = false) {{
    dut.chi_txLinkActiveReq = 1;
    dut.chi_txSActive = 1;
    dut.chi_rxLinkActiveAck = dut.chi_rxLinkActiveReq ? 1 : 0;

    // Grant L-credits to SN-F TX RSP/DAT
    dut.chi_rxRsp_lcrdv = (dut.chi_rxLinkActiveAck && myRspCred < 4) ? 1 : 0;
    dut.chi_rxDat_lcrdv = (dut.chi_rxLinkActiveAck && myDatCred < 4) ? 1 : 0;

    // Drive CHI RX REQ / DAT to SN-F when peer credits available
    bool sendReq = !txReqQ.empty() && peerReqCred > 0 && dut.chi_txLinkActiveAck;
    dut.chi_txReq_flitPend = sendReq ? 1 : 0;
    dut.chi_txReq_flitV = sendReq ? 1 : 0;
    if (sendReq) {{ pack_req(dut.chi_txReq_flit.data(), txReqQ.front()); txReqQ.pop_front(); peerReqCred--; }}

    bool sendDat = !txDatQ.empty() && peerDatCred > 0 && dut.chi_txLinkActiveAck;
    dut.chi_txDat_flitPend = sendDat ? 1 : 0;
    dut.chi_txDat_flitV = sendDat ? 1 : 0;
    if (sendDat) {{ pack_dat(dut.chi_txDat_flit.data(), txDatQ.front()); txDatQ.pop_front(); peerDatCred--; }}

    // AXI5 subordinate ready & response channels
    dut.axi5_ar_ready = inject_stall ? 0 : 1;
    dut.axi5_aw_ready = inject_stall ? 0 : 1;
    dut.axi5_w_ready  = inject_stall ? 0 : 1;

    dut.axi5_b_valid = 0;
    if (!sub.b_q.empty() && sub.b_q.front().delay <= 0) {{
      dut.axi5_b_valid = 1;
      dut.axi5_b_bits_id = sub.b_q.front().id;
      dut.axi5_b_bits_resp = sub.b_q.front().resp;
    }}
    dut.axi5_r_valid = 0;
    if (!sub.r_q.empty() && sub.r_q.front().delay <= 0) {{
      dut.axi5_r_valid = 1;
      dut.axi5_r_bits_id = sub.r_q.front().id;
      dut.axi5_r_bits_resp = sub.r_q.front().resp;
      dut.axi5_r_bits_last = sub.r_q.front().last ? 1 : 0;
      dut.axi5_r_bits_poison = sub.r_q.front().poison;
      uint8_t rbeat_bytes[16];
      std::memcpy(rbeat_bytes, sub.r_q.front().data.data(), 16);
      {rdata_write}
    }}

    dut.clock_clock = 0;
    dut.eval();

    // Strict AXI5 AWAKEUP checks (pre-wake lead and hold through handshake)
    bool awkp = dut.axi5_awakeup != 0;
    if (!prevAwakeup && awkp) sawAwakeupRise = true;
    if (sawAwakeupRise && prevAwakeup && !awkp) sawAwakeupFall = true;
    if (dut.axi5_ar_valid || dut.axi5_aw_valid || dut.axi5_w_valid) {{
      assert(awkp && prevAwakeup && "AXI5 AWAKEUP must lead ARVALID/AWVALID/WVALID by >=1 cycle");
    }}
    if (prevArStall || prevAwStall || prevWStall) {{
      assert(awkp && "AXI5 AWAKEUP must not fall during VALID&&!READY stall");
    }}
    prevArStall = dut.axi5_ar_valid && !dut.axi5_ar_ready;
    prevAwStall = dut.axi5_aw_valid && !dut.axi5_aw_ready;
    prevWStall  = dut.axi5_w_valid  && !dut.axi5_w_ready;
    prevAwakeup = awkp;

    // Sample CHI credits & outputs
    if (dut.chi_txReq_lcrdv) peerReqCred++;
    if (dut.chi_txDat_lcrdv) peerDatCred++;
    if (dut.chi_rxRsp_lcrdv) myRspCred++;
    if (dut.chi_rxDat_lcrdv) myDatCred++;
    if (dut.chi_rxRsp_flitV) {{
      myRspCred--;
      auto r = unpack_rsp(dut.chi_rxRsp_flit.data());
      if (r.opcode != 0) rxRsps.push_back(r);
    }}
    if (dut.chi_rxDat_flitV) {{
      myDatCred--;
      auto d = unpack_dat(dut.chi_rxDat_flit.data());
      if (d.opcode != 0) rxDats.push_back(d);
    }}

    // Sample AXI5 AR/AW/W/B/R handshakes + strict ID uniqueness checks
    bool ar_fire = dut.axi5_ar_valid && dut.axi5_ar_ready;
    bool aw_fire = dut.axi5_aw_valid && dut.axi5_aw_ready;
    bool w_fire  = dut.axi5_w_valid  && dut.axi5_w_ready;
    bool b_fire  = dut.axi5_b_valid  && dut.axi5_b_ready;
    bool r_fire  = dut.axi5_r_valid  && dut.axi5_r_ready;

    if (ar_fire) {{
      uint8_t id = dut.axi5_ar_bits_id;
      assert(((sub.active_atomic_mask >> id) & 1u) == 0 && "ARID collided with active atomic AWID");
      sub.active_ar_mask |= (1u << id);
      uint64_t addr = dut.axi5_ar_bits_addr;
      int len = dut.axi5_ar_bits_len;
      uint64_t base_a = addr & ~uint64_t(AXI_BYTES - 1);
      for (int b = 0; b <= len; ++b) {{
        Axi5Subordinate::PendingR pr{{}};
        pr.id = id;
        pr.resp = 0;
        pr.poison = sub.force_rpoison ? uint8_t((1u << POISON_BITS) - 1u) : 0;
        pr.last = (b == len);
        pr.delay = 2 + b;
        uint64_t ba = base_a + uint64_t(b) * AXI_BYTES;
        for (int i = 0; i < AXI_BYTES; ++i) pr.data[i] = sub.mem[ba - sub.ram_base + i];
        sub.r_q.push_back(pr);
      }}
    }}
    if (aw_fire) {{
      uint8_t id = dut.axi5_aw_bits_id;
      uint8_t atop = dut.axi5_aw_bits_atop;
      if (atop != 0) {{
        assert(dut.axi5_aw_bits_lock == 0 && "AWLOCK must be 0 for atomic");
        assert(dut.axi5_aw_bits_cache != 1 && "AWCACHE Device Bufferable (1) is illegal for atomic");
        assert(sub.wr_q.empty() && "Atomic AW must drain prior W bursts first");
        assert(((sub.active_ar_mask >> id) & 1u) == 0 && "Atomic AWID collided with active ARID");
        assert(((sub.active_aw_mask >> id) & 1u) == 0 && "Atomic AWID collided with active AWID");
        assert(((sub.active_atomic_mask >> id) & 1u) == 0 && "Atomic AWID collided with active Atomic AWID");
        assert(!(ar_fire && dut.axi5_ar_bits_id == id) && "Same-cycle ARID/Atomic AWID collision");
        sub.active_atomic_mask |= (1u << id);
        sub.atomic_b_done[id] = false;
        sub.atomic_r_done[id] = false;
        sub.atomic_has_r[id] = ((atop & 0x20u) != 0);
      }} else {{
        assert(((sub.active_atomic_mask >> id) & 1u) == 0 && "Non-atomic AWID collided with active atomic");
        sub.active_aw_mask |= (1u << id);
      }}
      Axi5Subordinate::ActiveWr aw{{}};
      aw.id = id;
      aw.addr = dut.axi5_aw_bits_addr;
      aw.len = dut.axi5_aw_bits_len;
      aw.size = dut.axi5_aw_bits_size;
      aw.burst = dut.axi5_aw_bits_burst;
      aw.atop = atop;
      aw.beat = 0;
      // Optional early R response right after AW before WLAST (legal per ARM IHI 0022L)
      if (sub.atomic_resp_mode == 3 && atop == 0x31 && aw.len > 0) {{
        int half = ((int(aw.len) + 1) * (1 << aw.size)) / 2;
        sub.queue_atomic_r(id, aw.addr, half, 0);
        aw.early_r_queued = true;
      }}
      sub.wr_q.push_back(aw);
    }}
    if (w_fire) {{
      assert(!sub.wr_q.empty());
      auto& w = sub.wr_q.front();
      {wdata_read}
      std::array<uint8_t, 16> bcopy{{}};
      std::memcpy(bcopy.data(), beat_bytes, AXI_BYTES);
      w.beats.push_back(bcopy);
      w.strbs.push_back(dut.axi5_w_bits_strb);
      uint8_t wp = dut.axi5_w_bits_poison;
      w.poisons.push_back(wp);
      sub.seen_wpoisons.push_back(wp);
      if (wp != 0) sub.total_wpoison_nonzero++;
      if (dut.axi5_w_bits_last) {{
        assert(w.beats.size() == size_t(w.len) + 1);
        auto done_w = w;
        sub.wr_q.pop_front();
        sub.execute_write_or_atomic(done_w);
      }}
    }}
    if (b_fire) {{
      uint8_t id = sub.b_q.front().id;
      sub.b_q.pop_front();
      if ((sub.active_atomic_mask >> id) & 1u) {{
        sub.atomic_b_done[id] = true;
        if (!sub.atomic_has_r[id] || sub.atomic_r_done[id]) sub.active_atomic_mask &= ~(1u << id);
      }} else {{
        sub.active_aw_mask &= ~(1u << id);
      }}
    }}
    if (r_fire) {{
      auto pr = sub.r_q.front();
      sub.r_q.pop_front();
      if (pr.last) {{
        if ((sub.active_atomic_mask >> pr.id) & 1u) {{
          sub.atomic_r_done[pr.id] = true;
          if (sub.atomic_b_done[pr.id]) sub.active_atomic_mask &= ~(1u << pr.id);
        }} else {{
          sub.active_ar_mask &= ~(1u << pr.id);
        }}
      }}
    }}
    for (auto& b : sub.b_q) if (b.delay > 0) b.delay--;
    for (auto& r : sub.r_q) if (r.delay > 0) r.delay--;

    dut.clock_clock = 1;
    dut.eval();
    cyc++;
  }}

  void bringup() {{
    for (int i = 0; i < 40; ++i) step();
    assert(peerReqCred >= 2 && peerDatCred >= 2);
  }}

  void send_wr_data(uint16_t dbid, uint64_t addr, const uint8_t* bytes, int nbytes, uint8_t respErr = 0) {{
    // Pack into 256-bit CHI DAT beat(s)
    DatFields d{{}};
    d.tgtId = 32; d.srcId = 16; d.txnId = dbid; d.homeNid = 16;
    d.opcode = 3; // NonCopyBackWrData
    d.respErr = respErr;
    d.dataId = ((addr >> 5) & 1u) ? 2 : 0;
    uint32_t beat_base = uint32_t(addr & ~31ULL);
    uint8_t buf[32]{{}};
    uint32_t be = 0;
    for (int i = 0; i < nbytes; ++i) {{
      uint32_t off = uint32_t((addr + i) - beat_base);
      assert(off < 32);
      buf[off] = bytes[i];
      be |= (1u << off);
    }}
    d.be = be;
    for (int w = 0; w < 4; ++w) std::memcpy(&d.data[w], &buf[w * 8], 8);
    txDatQ.push_back(d);
  }}

  RspFields wait_rsp(int max_c = 120) {{
    for (int i = 0; i < max_c; ++i) {{
      step((i % 7) == 3);
      if (!rxRsps.empty()) {{ auto r = rxRsps.front(); rxRsps.pop_front(); return r; }}
    }}
    assert(false && "Timed out waiting for CHI RSP");
    return {{}};
  }}

  DatFields wait_dat(int max_c = 120) {{
    for (int i = 0; i < max_c; ++i) {{
      step((i % 7) == 5);
      if (!rxDats.empty()) {{ auto d = rxDats.front(); rxDats.pop_front(); return d; }}
    }}
    assert(false && "Timed out waiting for CHI DAT");
    return {{}};
  }}

  void wait_idle() {{
    for (int i = 0; i < 60; ++i) {{
      step();
      if (dut.idle && !dut.axi5_awakeup) return;
    }}
    assert(dut.idle && !dut.axi5_awakeup && "Bridge did not return to idle / deassert AWAKEUP");
  }}
}};

int main() {{
  SnfAxi5Harness h;
  h.reset();
  h.bringup();

  // 1. All 8 AtomicStore opcodes (0x28..0x2F) across 4B/8B
  for (int op = 0; op < 8; ++op) {{
    uint64_t addr = h.sub.ram_base + 0x100ULL + uint64_t(op) * 8ULL;
    uint64_t init = (op == 4 || op == 5) ? 0xfffffffffffffff0ULL : (0x1000ULL + op * 0x11ULL);
    uint64_t arg  = (op == 4 || op == 5) ? 0x0000000000000005ULL : 0x00000000000000ffULL;
    h.sub.write_le(addr, 8, init);
    ReqFields r{{}};
    r.tgtId = 32; r.srcId = 16; r.txnId = uint16_t(0x10 + op); r.returnNid = 16; r.returnTxnId = r.txnId;
    r.opcode = uint8_t(0x28 + op); r.size = 3; r.addr = addr; r.memAttr = 0x1;
    h.txReqQ.push_back(r);
    auto dbid = h.wait_rsp();
    assert(dbid.opcode == 0x06 && dbid.txnId == r.txnId);
    uint8_t argb[8]; std::memcpy(argb, &arg, 8);
    h.send_wr_data(dbid.dbid, addr, argb, 8);
    auto comp = h.wait_rsp();
    assert(comp.opcode == 0x04 && comp.txnId == r.txnId && comp.respErr == 0);
    uint64_t got = h.sub.read_le(addr, 8);
    uint64_t exp = 0;
    switch (op) {{
      case 0: exp = init + arg; break;
      case 1: exp = init & ~arg; break;
      case 2: exp = init ^ arg; break;
      case 3: exp = init | arg; break;
      case 4: exp = (int64_t(init) > int64_t(arg)) ? init : arg; break;
      case 5: exp = (int64_t(init) < int64_t(arg)) ? init : arg; break;
      case 6: exp = (init > arg) ? init : arg; break;
      case 7: exp = (init < arg) ? init : arg; break;
    }}
    assert(got == exp);
  }}
  h.wait_idle();

  // 2. All 8 AtomicLoad opcodes (0x30..0x37) across B-before-R, R-before-B, and same-cycle B+R
  for (int op = 0; op < 8; ++op) {{
    h.sub.atomic_resp_mode = op % 3;
    uint64_t addr = h.sub.ram_base + 0x200ULL + uint64_t(op) * 8ULL;
    uint64_t init = 0x0102030405060700ULL + op;
    uint64_t arg  = 0x0000000000000015ULL;
    h.sub.write_le(addr, 8, init);
    ReqFields r{{}};
    r.tgtId = 32; r.srcId = 16; r.txnId = uint16_t(0x20 + op); r.returnNid = 16; r.returnTxnId = r.txnId;
    r.opcode = uint8_t(0x30 + op); r.size = 3; r.addr = addr; r.memAttr = 0x1;
    h.txReqQ.push_back(r);
    auto dbid = h.wait_rsp();
    assert(dbid.opcode == 0x06);
    uint8_t argb[8]; std::memcpy(argb, &arg, 8);
    h.send_wr_data(dbid.dbid, addr, argb, 8);
    auto dat = h.wait_dat();
    assert(dat.opcode == 4 && dat.txnId == r.txnId && dat.respErr == 0 && dat.resp == 0);
    int widx = int((addr >> 3) & 3u);
    assert(dat.data[widx] == init);
  }}
  h.wait_idle();

  // 3. AtomicSwap (0x38) on 4-byte and 8-byte operands
  for (int sz = 2; sz <= 3; ++sz) {{
    int nb = 1 << sz;
    uint64_t addr = h.sub.ram_base + 0x300ULL + uint64_t(sz) * 8ULL;
    uint64_t init = (sz == 2) ? 0xdeadbeefULL : 0x1122334455667788ULL;
    uint64_t swpv = (sz == 2) ? 0xcafebabeULL : 0xaabbccddeeff0011ULL;
    h.sub.write_le(addr, nb, init);
    ReqFields r{{}};
    r.tgtId = 32; r.srcId = 16; r.txnId = uint16_t(0x30 + sz); r.returnNid = 16; r.returnTxnId = r.txnId;
    r.opcode = 0x38; r.size = uint8_t(sz); r.addr = addr; r.memAttr = 0x1;
    h.txReqQ.push_back(r);
    auto dbid = h.wait_rsp();
    uint8_t argb[8]; std::memcpy(argb, &swpv, 8);
    h.send_wr_data(dbid.dbid, addr, argb, nb);
    auto dat = h.wait_dat();
    assert(dat.opcode == 4 && dat.respErr == 0);
    uint64_t word = dat.data[(addr >> 3) & 3u];
    uint64_t old_extracted = (word >> ((addr & 7u) * 8u)) & ((nb == 8) ? ~0ULL : ((1ULL << (nb * 8)) - 1ULL));
    assert(old_extracted == init);
    assert(h.sub.read_le(addr, nb) == swpv);
  }}
  h.wait_idle();

  // 4. AtomicCompare (0x39): lower-half INCR and upper-half WRAP across 2B..32B, match & mismatch, plus early-R before WLAST
  for (int sz = 1; sz <= 5; ++sz) {{
    int total = 1 << sz;
    int half = total / 2;
    for (int upper = 0; upper <= 1; ++upper) {{
      for (int do_match = 0; do_match <= 1; ++do_match) {{
        h.sub.atomic_resp_mode = (upper == 1 && sz >= 4) ? 3 : ((sz + upper) % 3);
        uint64_t base = h.sub.ram_base + 0x400ULL + uint64_t((sz * 4 + upper * 2 + do_match) * 64);
        uint64_t addr = base + (upper ? uint64_t(half) : 0ULL);
        uint8_t init_b[16]{{}}, cmp_b[16]{{}}, swp_b[16]{{}};
        for (int i = 0; i < half; ++i) {{
          init_b[i] = uint8_t(0x20 + sz * 7 + i);
          cmp_b[i]  = do_match ? init_b[i] : uint8_t(init_b[i] ^ 0x55);
          swp_b[i]  = uint8_t(0x90 + sz * 5 + i);
          h.sub.mem[addr - h.sub.ram_base + i] = init_b[i];
        }}
        // Place compare at addr (half bytes) and swap at other half of the total-aligned block
        uint8_t block_b[32]{{}};
        if (!upper) {{
          std::memcpy(&block_b[0], cmp_b, half);
          std::memcpy(&block_b[half], swp_b, half);
        }} else {{
          std::memcpy(&block_b[0], swp_b, half);
          std::memcpy(&block_b[half], cmp_b, half);
        }}
        ReqFields r{{}};
        r.tgtId = 32; r.srcId = 16; r.txnId = uint16_t(0x100 + sz * 8 + upper * 4 + do_match);
        r.returnNid = 16; r.returnTxnId = r.txnId;
        r.opcode = 0x39; r.size = uint8_t(sz); r.addr = addr; r.memAttr = 0x1;
        h.txReqQ.push_back(r);
        auto dbid = h.wait_rsp();
        assert(dbid.opcode == 0x06);
        h.send_wr_data(dbid.dbid, base, block_b, total);
        auto dat = h.wait_dat();
        assert(dat.opcode == 4 && dat.txnId == r.txnId && dat.respErr == 0);
        // Verify returned old data at addr matches init_b
        uint8_t dat_bytes[32];
        for (int w = 0; w < 4; ++w) std::memcpy(&dat_bytes[w * 8], &dat.data[w], 8);
        uint32_t off = uint32_t(addr & 31u);
        for (int i = 0; i < half; ++i) assert(dat_bytes[off + i] == init_b[i]);
        // Verify memory updated iff do_match
        for (int i = 0; i < half; ++i) {{
          uint8_t exp_m = do_match ? swp_b[i] : init_b[i];
          assert(h.sub.mem[addr - h.sub.ram_base + i] == exp_m);
        }}
      }}
    }}
  }}
  h.wait_idle();

  // 5. Concurrent non-atomic ReadNoSnp + WriteNoSnpPtl + AtomicLoad simultaneously (ID uniqueness stress)
  {{
    uint64_t a0 = h.sub.ram_base + 0x2000ULL;
    uint64_t a1 = h.sub.ram_base + 0x2040ULL;
    uint64_t a2 = h.sub.ram_base + 0x2080ULL;
    h.sub.write_le(a0, 8, 0xaaaa111122223333ULL);
    h.sub.write_le(a2, 8, 0x0000000000001000ULL);
    ReqFields r0{{}}; r0.tgtId=32; r0.srcId=16; r0.txnId=0x200; r0.returnNid=16; r0.returnTxnId=0x200; r0.opcode=0x04; r0.size=3; r0.addr=a0; r0.memAttr=0x1;
    ReqFields r1{{}}; r1.tgtId=32; r1.srcId=16; r1.txnId=0x201; r1.returnNid=16; r1.returnTxnId=0x201; r1.opcode=0x1c; r1.size=3; r1.addr=a1; r1.memAttr=0x1;
    ReqFields r2{{}}; r2.tgtId=32; r2.srcId=16; r2.txnId=0x202; r2.returnNid=16; r2.returnTxnId=0x202; r2.opcode=0x30; r2.size=3; r2.addr=a2; r2.memAttr=0x1;
    h.txReqQ.push_back(r0); h.txReqQ.push_back(r1); h.txReqQ.push_back(r2);
    int got_comp = 0, got_dat = 0;
    uint64_t wv = 0x5555666677778888ULL, av = 0x42ULL;
    for (int i = 0; i < 200 && (got_comp < 1 || got_dat < 2); ++i) {{
      h.step();
      while (!h.rxRsps.empty()) {{
        auto rsp = h.rxRsps.front(); h.rxRsps.pop_front();
        if (rsp.opcode == 0x06) {{
          if (rsp.txnId == 0x201) {{ uint8_t b[8]; std::memcpy(b, &wv, 8); h.send_wr_data(rsp.dbid, a1, b, 8); }}
          if (rsp.txnId == 0x202) {{ uint8_t b[8]; std::memcpy(b, &av, 8); h.send_wr_data(rsp.dbid, a2, b, 8); }}
        }} else if (rsp.opcode == 0x04) {{
          got_comp++;
        }}
      }}
      while (!h.rxDats.empty()) {{ h.rxDats.pop_front(); got_dat++; }}
    }}
    assert(got_comp == 1 && got_dat == 2);
    assert(h.sub.read_le(a1, 8) == wv);
    assert(h.sub.read_le(a2, 8) == 0x1042ULL);
  }}
  h.wait_idle();

  // 6. WPOISON (from CHI RespErr=ErrDERR) & RPOISON -> CHI CompData.RespErr = ErrDERR (2)
  {{
    uint64_t addr = h.sub.ram_base + 0x3000ULL;
    uint64_t val = 0xdead0000beef0000ULL;
    ReqFields rw{{}}; rw.tgtId=32; rw.srcId=16; rw.txnId=0x300; rw.returnNid=16; rw.returnTxnId=0x300;
    rw.opcode=0x1c; rw.size=3; rw.addr=addr; rw.memAttr=0x1;
    h.txReqQ.push_back(rw);
    auto dbid = h.wait_rsp();
    uint8_t vb[8]; std::memcpy(vb, &val, 8);
    h.send_wr_data(dbid.dbid, addr, vb, 8, /*respErr=ErrDERR*/ 2);
    auto comp = h.wait_rsp();
    assert(comp.opcode == 0x04);
    assert(h.sub.total_wpoison_nonzero >= 1);

    // RPOISON on ReadNoSnp -> CompData.RespErr == ErrDERR (2)
    h.sub.force_rpoison = true;
    ReqFields rr{{}}; rr.tgtId=32; rr.srcId=16; rr.txnId=0x301; rr.returnNid=16; rr.returnTxnId=0x301;
    rr.opcode=0x04; rr.size=3; rr.addr=addr; rr.memAttr=0x1;
    h.txReqQ.push_back(rr);
    auto rdat = h.wait_dat();
    assert(rdat.opcode == 4 && rdat.respErr == 2 && "RPOISON must map to CHI ErrDERR");

    // RPOISON on AtomicLoad -> CompData.RespErr == ErrDERR (2)
    ReqFields ra{{}}; ra.tgtId=32; ra.srcId=16; ra.txnId=0x302; ra.returnNid=16; ra.returnTxnId=0x302;
    ra.opcode=0x30; ra.size=3; ra.addr=addr; ra.memAttr=0x1;
    h.txReqQ.push_back(ra);
    auto adbid = h.wait_rsp();
    h.send_wr_data(adbid.dbid, addr, vb, 8);
    auto adat = h.wait_dat();
    assert(adat.opcode == 4 && adat.respErr == 2 && "Atomic RPOISON must map to CHI ErrDERR");
    h.sub.force_rpoison = false;

    // 7. Same-cycle R(SLVERR) + B(OKAY) on AtomicLoad must preserve NDERR (3), and NDERR beats DERR (RPOISON)
    h.sub.atomic_resp_mode = 2; // same-cycle B + R
    h.sub.force_rresp_slverr = true;
    h.sub.force_rpoison = false;
    ReqFields re{{}}; re.tgtId=32; re.srcId=16; re.txnId=0x303; re.returnNid=16; re.returnTxnId=0x303;
    re.opcode=0x30; re.size=3; re.addr=addr; re.memAttr=0x3; // Device+EWA -> AWCACHE must clamp to 0
    h.txReqQ.push_back(re);
    auto edbid = h.wait_rsp();
    h.send_wr_data(edbid.dbid, addr, vb, 8);
    auto edat = h.wait_dat();
    assert(edat.opcode == 4 && edat.respErr == 3 && "Same-cycle R(SLVERR)+B(OKAY) must report CHI ErrNDERR");

    // Both R(SLVERR) and RPOISON!=0 -> ErrNDERR (3) takes priority over ErrDERR (2)
    h.sub.force_rpoison = true;
    ReqFields rep{{}}; rep.tgtId=32; rep.srcId=16; rep.txnId=0x304; rep.returnNid=16; rep.returnTxnId=0x304;
    rep.opcode=0x30; rep.size=3; rep.addr=addr; rep.memAttr=0x1;
    h.txReqQ.push_back(rep);
    auto epdbid = h.wait_rsp();
    h.send_wr_data(epdbid.dbid, addr, vb, 8);
    auto epdat = h.wait_dat();
    assert(epdat.opcode == 4 && epdat.respErr == 3 && "ErrNDERR must take priority over ErrDERR");
    h.sub.force_rresp_slverr = false;
    h.sub.force_rpoison = false;
  }}
  h.wait_idle();

  assert(h.sawAwakeupRise && h.sawAwakeupFall);
  std::printf("PASS SN-F AXI5 (%db): atomics=%llu wpoison_nonzero=%llu cycles=%llu\\n",
              {axi_data_bits}, (unsigned long long)h.sub.total_atomics,
              (unsigned long long)h.sub.total_wpoison_nonzero, (unsigned long long)h.cyc);
  return 0;
}}
"""
    )


@pytest.mark.parametrize("axi_data_bits", [128, 64])
def test_snf_axi5_verilator_atomics_wakeup_poison(tmp_path: Path, axi_data_bits: int) -> None:
    param = pure_rtl_param(dict(DEFAULT_SNF_AXI5_PARAM, axiDataBits=axi_data_bits))
    sv_dir = elaborate_zaozi_unit(
        generator="DitDahA1ChiSnfAxiBridge",
        param_dict=param,
        out_dir=tmp_path / f"snf_axi5_{axi_data_bits}",
        formal_layers=False,
    )
    verilator_lint_rtl(sv_dir, "DitDahA1ChiSnfAxiBridge", allow_unused_signal=True)
    out = _compile_and_run_verilator(
        sv_dir,
        "DitDahA1ChiSnfAxiBridge",
        _snf_axi5_sim_cpp(axi_data_bits),
        tmp_path / f"sim_snf_axi5_{axi_data_bits}",
    )
    assert f"PASS SN-F AXI5 ({axi_data_bits}b)" in out


# -----------------------------------------------------------------------------
# 3. SBY Formal Proofs + Negative Mutants for SN-F AXI5 L1 Bridge
# -----------------------------------------------------------------------------


def test_snf_axi5_sby_formal_and_negative_mutants(tmp_path: Path) -> None:
    res = run_chi_axi5_sby(tmp_path / "sby_axi5", prove_depth=12, cover_depth=32, max_workers=4)
    assert res["verilatorLint"] == "PASS"
    by_tag = {t["tag"]: t for t in res["tasks"]}
    assert by_tag["snf_axi5_128_prove"]["status"] == "PASS"
    assert by_tag["snf_axi5_64_prove"]["status"] == "PASS"
    assert by_tag["snf_axi5_128_cover"]["status"] == "PASS"
    for neg_tag in (
        "snf_axi5_neg_bad_awatop",
        "snf_axi5_neg_bad_atomic_burst",
        "snf_axi5_neg_narrow_wrap_multibeat",
        "snf_axi5_neg_awakeup_prewake",
        "snf_axi5_neg_atomic_wstrb_zero",
        "snf_axi5_neg_rpoison_drop",
    ):
        assert by_tag[neg_tag]["status"] == "CAUGHT"


# -----------------------------------------------------------------------------
# 4. Real Dual-Cluster External CHI-E Coherence Proof (ExposeRnf <-> ExposeCoherentPeer)
# -----------------------------------------------------------------------------


def _axi5_ram_tb_cpp(top: str, bin_path: Path, done_addr: int, check_code: str, max_cycles: int = 300_000) -> str:
    return f"""
#include <cassert>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <deque>
#include <fstream>
#include <vector>
#include "V{top}.h"
#include "verilated.h"

struct RdTxn {{ uint64_t addr; uint32_t id; uint32_t len; uint32_t beat; int delay; }};
struct WrTxn {{ uint64_t addr; uint32_t id; uint32_t len; uint32_t beat; }};

static uint64_t rd64(const std::vector<uint8_t>& mem, uint64_t a) {{
  uint64_t v = 0;
  if (a + 8 <= mem.size()) std::memcpy(&v, &mem[a], 8);
  return v;
}}

int main(int argc, char** argv) {{
  Verilated::commandArgs(argc, argv);
  auto* dut = new V{top};
  std::vector<uint8_t> mem(16 * 1024 * 1024, 0);
  std::ifstream f("{bin_path}", std::ios::binary);
  if (!f) {{ std::fprintf(stderr, "Cannot open binary\\n"); return 1; }}
  f.read(reinterpret_cast<char*>(mem.data()), mem.size());

  dut->reset_reset = 1;
  dut->axi5_ar_ready = 1;
  dut->axi5_aw_ready = 1;
  dut->axi5_w_ready = 1;
  dut->axi5_r_valid = 0;
  dut->axi5_b_valid = 0;
  dut->axi5_r_bits_poison = 0;
  for (int i = 0; i < 8; ++i) {{ dut->clock_clock = 0; dut->eval(); dut->clock_clock = 1; dut->eval(); }}
  dut->reset_reset = 0;

  std::deque<RdTxn> rd_q;
  std::deque<WrTxn> wr_q;
  std::deque<uint32_t> b_q;
  bool prev_awkp = false;
  bool saw_awkp_rise = false, saw_awkp_fall = false;
  uint64_t total_ar = 0, total_aw = 0;

  for (uint64_t cyc = 0; cyc < {max_cycles}ULL; ++cyc) {{
    dut->axi5_ar_ready = (rd_q.size() < 8) ? 1 : 0;
    dut->axi5_aw_ready = (wr_q.size() < 8) ? 1 : 0;
    dut->axi5_w_ready  = (!wr_q.empty()) ? 1 : 0;

    dut->axi5_r_valid = 0;
    if (!rd_q.empty() && rd_q.front().delay <= 0) {{
      auto& t = rd_q.front();
      dut->axi5_r_valid = 1;
      dut->axi5_r_bits_id = t.id;
      dut->axi5_r_bits_resp = 0;
      dut->axi5_r_bits_last = (t.beat == t.len) ? 1 : 0;
      dut->axi5_r_bits_poison = 0;
      uint64_t ba = (t.addr & ~15ULL) + uint64_t(t.beat) * 16ULL;
      for (int w = 0; w < 4; ++w) {{
        uint32_t v = 0;
        if (ba + w * 4 + 4 <= mem.size()) std::memcpy(&v, &mem[ba + w * 4], 4);
        dut->axi5_r_bits_data[w] = v;
      }}
    }}
    dut->axi5_b_valid = 0;
    if (!b_q.empty()) {{
      dut->axi5_b_valid = 1;
      dut->axi5_b_bits_id = b_q.front();
      dut->axi5_b_bits_resp = 0;
    }}

    dut->clock_clock = 0;
    dut->eval();

    bool awkp = dut->axi5_awakeup != 0;
    if (!prev_awkp && awkp) saw_awkp_rise = true;
    if (saw_awkp_rise && prev_awkp && !awkp) saw_awkp_fall = true;
    if (dut->axi5_ar_valid || dut->axi5_aw_valid || dut->axi5_w_valid) {{
      assert(awkp && prev_awkp && "Top-level AXI5 AWAKEUP must lead VALID by >=1 cycle");
    }}
    prev_awkp = awkp;

    if (dut->axi5_ar_valid && dut->axi5_ar_ready) {{
      total_ar++;
      rd_q.push_back({{dut->axi5_ar_bits_addr, uint32_t(dut->axi5_ar_bits_id), uint32_t(dut->axi5_ar_bits_len), 0, 2}});
    }}
    if (dut->axi5_r_valid && dut->axi5_r_ready) {{
      auto& t = rd_q.front();
      if (t.beat == t.len) rd_q.pop_front();
      else t.beat++;
    }}
    if (dut->axi5_aw_valid && dut->axi5_aw_ready) {{
      total_aw++;
      wr_q.push_back({{dut->axi5_aw_bits_addr, uint32_t(dut->axi5_aw_bits_id), uint32_t(dut->axi5_aw_bits_len), 0}});
    }}
    if (dut->axi5_w_valid && dut->axi5_w_ready) {{
      auto& t = wr_q.front();
      uint64_t ba = (t.addr & ~15ULL) + uint64_t(t.beat) * 16ULL;
      uint32_t strb = dut->axi5_w_bits_strb;
      for (int b = 0; b < 16; ++b) {{
        if ((strb >> b) & 1u) {{
          uint8_t byte_v = uint8_t((dut->axi5_w_bits_data[b / 4] >> (8 * (b % 4))) & 0xffu);
          if (ba + b < mem.size()) mem[ba + b] = byte_v;
        }}
      }}
      if (dut->axi5_w_bits_last) {{
        b_q.push_back(t.id);
        wr_q.pop_front();
      }} else {{
        t.beat++;
      }}
    }}
    if (dut->axi5_b_valid && dut->axi5_b_ready) b_q.pop_front();
    for (auto& t : rd_q) if (t.delay > 0) t.delay--;

    dut->clock_clock = 1;
    dut->eval();

    if (wr_q.empty() && rd64(mem, {done_addr}ULL) == 0xc04e501dcafebabeULL) {{
      {check_code}
      assert(saw_awkp_rise && "Expected AXI5 AWAKEUP assertion");
      std::printf("PASS {top} cycles=%llu ar=%llu aw=%llu awkp_fall=%d\\n",
                  (unsigned long long)cyc, (unsigned long long)total_ar,
                  (unsigned long long)total_aw, saw_awkp_fall ? 1 : 0);
      delete dut;
      return 0;
    }}
  }}
  std::fprintf(stderr, "FAIL {top}: timed out (done=0x%016llx)\\n", (unsigned long long)rd64(mem, {done_addr}ULL));
  delete dut;
  return 1;
}}
"""


def test_dual_cluster_external_chi_e_coherence_real_rtl(tmp_path: Path) -> None:
    """Two real DitDahA1 chiplets (ExposeCoherentPeer <-> ExposeRnf) exchange dirty cache lines over external CHI-E."""
    sv_dir = _lower_syntheke_sv("dual-cluster", "DitDahA1ChiDualCluster", tmp_path / "dual_elab")

    # Hart 0 (Cluster 0, ExposeCoherentPeer) and Hart 4 (Cluster 1, ExposeRnf nodeId=1):
    # 1. Hart 0 writes 8 distinct 64-bit dirty words at 0x2000 (stays dirty in Cluster 0 L1D/L2), sets flag0=1 at 0x2080.
    # 2. Hart 4 polls flag0==1 across external CHI-E, reads all 8 dirty words (hardware Snoop + DCT!), verifies exact sum,
    #    rewrites all 8 words at 0x2000 with new pattern (invalidates Cluster 0!), sets flag1=1 at 0x20c0.
    # 3. Hart 0 polls flag1==1, reads all 8 dirty words back from Cluster 1 across external CHI-E (DCT!), verifies exact
    #    sum, writes result words + done magic at 0x2100, and evicts them to RAM via L1D/L2 conflict-free store + flush.
    # Note: region [0..16MB) is cacheable; to ensure RAM sees 0x2100 without Zicbom we write to 0x2100 and evict
    # the set (2-way 8KB L1D = 64 sets -> +0x1000,+0x2000; 128KB 4-way L2 -> +0x8000*k for k=1..6).
    asm = r"""
.globl _start
_start:
    csrr t0, mhartid
    li t1, 4
    beq t0, t1, hart4_entry

hart0_entry:
    # Write 8 distinct 64-bit words into dirty cache line 0x2000
    li s0, 0x2000
    li t1, 0x1001
    li t2, 0
1:
    sd t1, 0(s0)
    addi s0, s0, 8
    addi t1, t1, 0x111
    addi t2, t2, 1
    li t3, 8
    blt t2, t3, 1b
    fence rw, rw
    # Signal Hart 4 via flag0 at 0x2080
    li s1, 0x2080
    li t1, 1
    sd t1, 0(s1)
    fence rw, rw

    # Wait for Hart 4 to modify 0x2000 and set flag1=1 at 0x20c0
    li s2, 0x20c0
2:
    ld t1, 0(s2)
    beqz t1, 2b
    fence rw, rw

    # Read back all 8 dirty words written by Hart 4 (must hit Cluster 1 via external CHI-E Snoop/DCT!)
    li s0, 0x2000
    li t4, 0
    li t2, 0
3:
    ld t1, 0(s0)
    add t4, t4, t1
    addi s0, s0, 8
    addi t2, t2, 1
    li t3, 8
    blt t2, t3, 3b

    # Expected sum of Hart 4 values: sum_{k=0..7} (0x5000 + k*0x200) = 8*0x5000 + 28*0x200 = 0x28000 + 0x3800 = 0x2b800
    li s3, 0x2100
    sd t4, 8(s3)
    li t5, 0x2b800
    bne t4, t5, hart0_fail
    li t6, 0xc04e501dcafebabe
    sd t6, 0(s3)
    fence rw, rw

    # Evict line 0x2100 from 2-way 8KB L1D and 4-way 128KB L2 so AXI5 RAM observes completion
    li t2, 1
    li t3, 12
4:
    slli t1, t2, 15
    add t1, t1, s3
    sd zero, 0(t1)
    addi t2, t2, 1
    blt t2, t3, 4b
    fence rw, rw
5:
    j 5b

hart0_fail:
    li t6, 0xbad00000bad00000
    sd t6, 0(s3)
    j 5b

hart4_entry:
    # Poll flag0 at 0x2080 written by Hart 0 (Cluster 0)
    li s1, 0x2080
1:
    ld t1, 0(s1)
    beqz t1, 1b
    fence rw, rw

    # Read all 8 dirty words from Cluster 0 over external CHI-E!
    # Expected sum: sum_{k=0..7} (0x1001 + k*0x111) = 8*0x1001 + 28*0x111 = 0x8008 + 0x1ddc = 0x9de4
    li s0, 0x2000
    li t4, 0
    li t2, 0
2:
    ld t1, 0(s0)
    add t4, t4, t1
    addi s0, s0, 8
    addi t2, t2, 1
    li t3, 8
    blt t2, t3, 2b

    li t5, 0x9de4
    bne t4, t5, hart4_spin

    # Store verified Hart 0 checksum at 0x2110 (same 64B line 0x2100!)
    li s3, 0x2110
    sd t4, 0(s3)

    # Rewrite all 8 words at 0x2000 with Hart 4 dirty values (invalidating Cluster 0!)
    li s0, 0x2000
    li t1, 0x5000
    li t2, 0
3:
    sd t1, 0(s0)
    addi s0, s0, 8
    addi t1, t1, 0x200
    addi t2, t2, 1
    li t3, 8
    blt t2, t3, 3b
    fence rw, rw

    # Signal Hart 0 via flag1 at 0x20c0
    li s2, 0x20c0
    li t1, 1
    sd t1, 0(s2)
    fence rw, rw
hart4_spin:
    j hart4_spin
"""
    bin_path = _assemble_rv64(asm, tmp_path, "dual_cluster_coh")
    check_code = """
      assert(rd64(mem, 0x2108ULL) == 0x2b800ULL && "Hart 0 did not receive Hart 4 dirty cache line over external CHI-E");
      assert(rd64(mem, 0x2110ULL) == 0x9de4ULL && "Hart 4 did not receive Hart 0 dirty cache line over external CHI-E");
      assert(!dut->peerStatus_trap && !dut->rnfStatus_trap);
"""
    out = _compile_and_run_verilator(
        sv_dir,
        "DitDahA1ChiDualCluster",
        _axi5_ram_tb_cpp("DitDahA1ChiDualCluster", bin_path, 0x2100, check_code),
        tmp_path / "sim_dual_cluster",
    )
    assert "PASS DitDahA1ChiDualCluster" in out


# -----------------------------------------------------------------------------
# 5. Real External CHI-E Peer RN-I IO-Coherence Proof (ExposeCoherentPeer + extChiPeerRni)
# -----------------------------------------------------------------------------


def test_external_chi_peer_rni_io_coherence_real_rtl(tmp_path: Path) -> None:
    """External CHI-E RN-I port automatically snoops internal A1 dirty caches on ReadOnce & WriteUniquePtl."""
    cfg = {
        "hartCount": 1,
        "physicalAddressBits": 48,
        "iCacheBytes": 8192,
        "dCacheBytes": 8192,
        "dCacheWays": 2,
        "dCacheRefillBytes": 64,
        "dCacheWriteback": True,
        "l2CacheBytes": 131072,
        "clusterInterconnect": True,
        "chiInterconnect": True,
        "chiTopology": "Crossbar",
        "chiPipelineStages": 1,
        "chiLCreditDepth": 4,
        "externalChiMode": "ExposeCoherentPeer",
        "externalChiPeerRnf": False,
        "externalChiPeerRni": True,
        "externalAxi5": False,
        "coherentDataBits": 256,
        "axiDataBits": 128,
        "virtualAddressBits": 0,
        "pmpEntries": 0,
        "enableM": True,
        "enableA": True,
        "enableInterrupts": False,
        "enableCounters": False,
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
            }
        ],
    }
    sv_dir = _build_ditdah_a1_rtl(cfg, tmp_path / "peer_rni_rtl")

    # Hart 0 writes dirty value 0x1122334455667788 at 0x2000 (stays dirty in L1D/L2!),
    # then polls 0x2000 until external RN-I overwrites it with 0xfeedface12345678,
    # then writes 0x9988776655443322 at 0x2040 (stays dirty!) for RN-I to read back!
    asm = r"""
.globl _start
_start:
    li s0, 0x2000
    li t0, 0x1122334455667788
    sd t0, 0(s0)
    fence rw, rw
    li t1, 0xfeedface12345678
1:
    ld t2, 0(s0)
    bne t2, t1, 1b
    li s1, 0x2040
    li t3, 0x9988776655443322
    sd t3, 0(s1)
    fence rw, rw
2:
    j 2b
"""
    bin_path = _assemble_rv64(asm, tmp_path, "peer_rni_prog")
    cpp = (
        '#include "VDitDahA1.h"\n'
        + CHI_CODEC_CPP
        + f"""
#include <fstream>
struct RdTxn {{ uint64_t addr; uint32_t id; uint32_t len; uint32_t beat; int delay; }};
struct WrTxn {{ uint64_t addr; uint32_t id; uint32_t len; uint32_t beat; }};

int main(int argc, char** argv) {{
  Verilated::commandArgs(argc, argv);
  auto* dut = new VDitDahA1;
  std::vector<uint8_t> mem(16 * 1024 * 1024, 0);
  std::ifstream f("{bin_path}", std::ios::binary);
  assert(bool(f));
  f.read(reinterpret_cast<char*>(mem.data()), mem.size());

  std::memset(&dut->extChiPeerRni_txReq_flit, 0, sizeof(dut->extChiPeerRni_txReq_flit));
  std::memset(&dut->extChiPeerRni_txRsp_flit, 0, sizeof(dut->extChiPeerRni_txRsp_flit));
  std::memset(&dut->extChiPeerRni_txDat_flit, 0, sizeof(dut->extChiPeerRni_txDat_flit));
  dut->reset_reset = 1;
  dut->axi_ar_ready = 1; dut->axi_aw_ready = 1; dut->axi_w_ready = 1;
  dut->axi_r_valid = 0; dut->axi_b_valid = 0;
  dut->extChiPeerRni_txSActive = 0;
  dut->extChiPeerRni_txLinkActiveReq = 0;
  dut->extChiPeerRni_rxLinkActiveAck = 0;
  dut->extChiPeerRni_txReq_flitPend = 0; dut->extChiPeerRni_txReq_flitV = 0;
  dut->extChiPeerRni_txRsp_flitPend = 0; dut->extChiPeerRni_txRsp_flitV = 0;
  dut->extChiPeerRni_txDat_flitPend = 0; dut->extChiPeerRni_txDat_flitV = 0;
  dut->extChiPeerRni_rxRsp_lcrdv = 0; dut->extChiPeerRni_rxDat_lcrdv = 0;
  for (int i = 0; i < 8; ++i) {{ dut->clock_clock = 0; dut->eval(); dut->clock_clock = 1; dut->eval(); }}
  dut->reset_reset = 0;

  std::deque<RdTxn> rd_q; std::deque<WrTxn> wr_q; std::deque<uint32_t> b_q;
  int reqCred = 0, rspCred = 0, datCred = 0;
  int myRspCred = 0, myDatCred = 0;
  std::deque<ReqFields> txReqQ;
  std::deque<RspFields> txRspQ;
  std::deque<DatFields> txDatQ;
  int phase = 0; // 0=wait boot+ReadOnce 0x2000, 1=wait ReadOnce dat, 2=WriteUniquePtl 0x2000, 3=wait DBID, 4=wait Comp, 5=ReadOnce 0x2040, 6=done
  uint64_t next_poll_cyc = 500;
  uint16_t cur_txn = 1;

  for (uint64_t cyc = 0; cyc < 100000ULL; ++cyc) {{
    dut->extChiPeerRni_txLinkActiveReq = 1;
    dut->extChiPeerRni_txSActive = 1;
    dut->extChiPeerRni_rxLinkActiveAck = dut->extChiPeerRni_rxLinkActiveReq ? 1 : 0;
    dut->extChiPeerRni_rxRsp_lcrdv = (dut->extChiPeerRni_rxLinkActiveAck && myRspCred < 4) ? 1 : 0;
    dut->extChiPeerRni_rxDat_lcrdv = (dut->extChiPeerRni_rxLinkActiveAck && myDatCred < 4) ? 1 : 0;

    if (dut->extChiPeerRni_txLinkActiveAck && dut->extChiPeerRni_rxLinkActiveAck) {{
      if (phase == 0 && cyc >= next_poll_cyc && txReqQ.empty()) {{
        ReqFields r{{}}; r.tgtId=16; r.srcId=8; r.txnId=cur_txn++; r.opcode=0x03; /*ReadOnce*/ r.size=3; r.addr=0x2000; r.memAttr=0xd; r.snpAttr=1;
        txReqQ.push_back(r);
        phase = 1;
      }} else if (phase == 2 && txReqQ.empty()) {{
        ReqFields r{{}}; r.tgtId=16; r.srcId=8; r.txnId=cur_txn++; r.opcode=0x18; /*WriteUniquePtl*/ r.size=3; r.addr=0x2000; r.memAttr=0xd; r.snpAttr=1;
        txReqQ.push_back(r);
        phase = 3;
      }} else if (phase == 5 && cyc >= next_poll_cyc && txReqQ.empty()) {{
        ReqFields r{{}}; r.tgtId=16; r.srcId=8; r.txnId=cur_txn++; r.opcode=0x03; /*ReadOnce*/ r.size=3; r.addr=0x2040; r.memAttr=0xd; r.snpAttr=1;
        txReqQ.push_back(r);
        phase = 6;
      }}
    }}

    bool sReq = !txReqQ.empty() && reqCred > 0;
    dut->extChiPeerRni_txReq_flitPend = sReq ? 1 : 0; dut->extChiPeerRni_txReq_flitV = sReq ? 1 : 0;
    if (sReq) {{ pack_req(dut->extChiPeerRni_txReq_flit.data(), txReqQ.front()); txReqQ.pop_front(); reqCred--; }}

    bool sRsp = !txRspQ.empty() && rspCred > 0;
    dut->extChiPeerRni_txRsp_flitPend = sRsp ? 1 : 0; dut->extChiPeerRni_txRsp_flitV = sRsp ? 1 : 0;
    if (sRsp) {{ pack_rsp(dut->extChiPeerRni_txRsp_flit.data(), txRspQ.front()); txRspQ.pop_front(); rspCred--; }}

    bool sDat = !txDatQ.empty() && datCred > 0;
    dut->extChiPeerRni_txDat_flitPend = sDat ? 1 : 0; dut->extChiPeerRni_txDat_flitV = sDat ? 1 : 0;
    if (sDat) {{ pack_dat(dut->extChiPeerRni_txDat_flit.data(), txDatQ.front()); txDatQ.pop_front(); datCred--; }}

    // Standard AXI4 RAM
    dut->axi_ar_ready = (rd_q.size() < 8) ? 1 : 0;
    dut->axi_aw_ready = (wr_q.size() < 8) ? 1 : 0;
    dut->axi_w_ready  = (!wr_q.empty()) ? 1 : 0;
    dut->axi_r_valid = 0;
    if (!rd_q.empty() && rd_q.front().delay <= 0) {{
      auto& t = rd_q.front();
      dut->axi_r_valid = 1; dut->axi_r_bits_id = t.id; dut->axi_r_bits_resp = 0;
      dut->axi_r_bits_last = (t.beat == t.len) ? 1 : 0;
      uint64_t ba = (t.addr & ~15ULL) + uint64_t(t.beat) * 16ULL;
      for (int w = 0; w < 4; ++w) {{ uint32_t v = 0; if (ba + w * 4 + 4 <= mem.size()) std::memcpy(&v, &mem[ba + w * 4], 4); dut->axi_r_bits_data[w] = v; }}
    }}
    dut->axi_b_valid = 0;
    if (!b_q.empty()) {{ dut->axi_b_valid = 1; dut->axi_b_bits_id = b_q.front(); dut->axi_b_bits_resp = 0; }}

    dut->clock_clock = 0; dut->eval();

    if (dut->extChiPeerRni_txReq_lcrdv) reqCred++;
    if (dut->extChiPeerRni_txRsp_lcrdv) rspCred++;
    if (dut->extChiPeerRni_txDat_lcrdv) datCred++;
    if (dut->extChiPeerRni_rxRsp_lcrdv) myRspCred++;
    if (dut->extChiPeerRni_rxDat_lcrdv) myDatCred++;

    if (dut->extChiPeerRni_rxRsp_flitV) {{
      myRspCred--;
      auto rsp = unpack_rsp(dut->extChiPeerRni_rxRsp_flit.data());
      if (phase == 3 && (rsp.opcode == 0x05 || rsp.opcode == 0x06)) {{
        DatFields d{{}};
        d.tgtId = 16; d.srcId = 8; d.txnId = rsp.dbid; d.homeNid = 16;
        d.opcode = 3; // NonCopyBackWrData
        d.be = 0xffu; d.dataId = 0;
        d.data[0] = 0xfeedface12345678ULL;
        txDatQ.push_back(d);
        phase = (rsp.opcode == 0x05) ? 5 : 4;
        if (phase == 5) next_poll_cyc = cyc + 100;
      }} else if (phase == 4 && rsp.opcode == 0x04) {{
        phase = 5;
        next_poll_cyc = cyc + 100;
      }}
    }}
    if (dut->extChiPeerRni_rxDat_flitV) {{
      myDatCred--;
      auto dat = unpack_dat(dut->extChiPeerRni_rxDat_flit.data());
      if (dat.opcode == 4) {{
        if (phase == 1) {{
          if (dat.data[0] == 0x1122334455667788ULL) {{
            phase = 2;
          }} else {{
            phase = 0;
            next_poll_cyc = cyc + 100;
          }}
        }} else if (phase == 6) {{
          if (dat.data[0] == 0x9988776655443322ULL) {{
            assert(!dut->status_trap);
            std::printf("PASS extChiPeerRni IO-coherence cycles=%llu\\n", (unsigned long long)cyc);
            delete dut;
            return 0;
          }} else {{
            phase = 5;
            next_poll_cyc = cyc + 100;
          }}
        }}
      }}
    }}

    if (dut->axi_ar_valid && dut->axi_ar_ready) rd_q.push_back({{dut->axi_ar_bits_addr, uint32_t(dut->axi_ar_bits_id), uint32_t(dut->axi_ar_bits_len), 0, 2}});
    if (dut->axi_r_valid && dut->axi_r_ready) {{ if (rd_q.front().beat == rd_q.front().len) rd_q.pop_front(); else rd_q.front().beat++; }}
    if (dut->axi_aw_valid && dut->axi_aw_ready) wr_q.push_back({{dut->axi_aw_bits_addr, uint32_t(dut->axi_aw_bits_id), uint32_t(dut->axi_aw_bits_len), 0}});
    if (dut->axi_w_valid && dut->axi_w_ready) {{
      auto& t = wr_q.front();
      uint64_t ba = (t.addr & ~15ULL) + uint64_t(t.beat) * 16ULL;
      for (int b = 0; b < 16; ++b) if ((dut->axi_w_bits_strb >> b) & 1u) {{
        uint8_t bv = uint8_t((dut->axi_w_bits_data[b / 4] >> (8 * (b % 4))) & 0xffu);
        if (ba + b < mem.size()) mem[ba + b] = bv;
      }}
      if (dut->axi_w_bits_last) {{ b_q.push_back(t.id); wr_q.pop_front(); }} else t.beat++;
    }}
    if (dut->axi_b_valid && dut->axi_b_ready) b_q.pop_front();
    for (auto& t : rd_q) if (t.delay > 0) t.delay--;

    dut->clock_clock = 1; dut->eval();
  }}
  std::fprintf(stderr, "FAIL extChiPeerRni: timed out at phase=%d\\n", phase);
  delete dut;
  return 1;
}}
"""
    )
    out = _compile_and_run_verilator(sv_dir, "DitDahA1", cpp, tmp_path / "sim_peer_rni")
    assert "PASS extChiPeerRni IO-coherence" in out


# -----------------------------------------------------------------------------
# 6. Real ExposeSnf Mode Proof (DitDahA1 ExposeSnf <-> External DitDahA1ChiSnfAxi5Port)
# -----------------------------------------------------------------------------


def test_external_chi_snf_mode_real_rtl(tmp_path: Path) -> None:
    """2-hart SMP DitDahA1 (ExposeSnf) wired directly to external AXI5 SN-F bridge over CHI-E."""
    sv_dir = _lower_syntheke_sv("ext-snf", "DitDahA1ChiExtSnfSystem", tmp_path / "ext_snf_elab")

    asm = r"""
.globl _start
_start:
    csrr t0, mhartid
    bnez t0, hart1_entry

hart0_entry:
    li s0, 0x3000
    li t1, 0x123456789abcdef0
    sd t1, 0(s0)
    fence rw, rw
    li s1, 0x3040
    li t2, 1
    sd t2, 0(s1)
    fence rw, rw

    li s2, 0x3080
1:
    ld t3, 0(s2)
    beqz t3, 1b
    fence rw, rw

    # Read value written by Hart 1 at 0x3000 (expected 0x123456789abcdef0 + 0x42)
    ld t4, 0(s0)
    li s3, 0x3100
    sd t4, 8(s3)
    li t5, 0x123456789abCDF32
    bne t4, t5, fail
    li t6, 0xc04e501dcafebabe
    sd t6, 0(s3)
    fence rw, rw

    # Evict 0x3100 to AXI5 RAM
    li t2, 1
    li t3, 12
2:
    slli t1, t2, 15
    add t1, t1, s3
    sd zero, 0(t1)
    addi t2, t2, 1
    blt t2, t3, 2b
    fence rw, rw
3:
    j 3b

fail:
    j 3b

hart1_entry:
    li s1, 0x3040
1:
    ld t1, 0(s1)
    beqz t1, 1b
    fence rw, rw
    li s0, 0x3000
    ld t2, 0(s0)
    addi t2, t2, 0x42
    sd t2, 0(s0)
    fence rw, rw
    li s2, 0x3080
    li t3, 1
    sd t3, 0(s2)
    fence rw, rw
2:
    j 2b
"""
    bin_path = _assemble_rv64(asm, tmp_path, "ext_snf_smp")
    check_code = """
      assert(rd64(mem, 0x3108ULL) == 0x123456789abcdf32ULL && "SMP result mismatch across external CHI-E SN-F");
      assert(!dut->cpuStatus_trap);
"""
    out = _compile_and_run_verilator(
        sv_dir,
        "DitDahA1ChiExtSnfSystem",
        _axi5_ram_tb_cpp("DitDahA1ChiExtSnfSystem", bin_path, 0x3100, check_code),
        tmp_path / "sim_ext_snf",
    )
    assert "PASS DitDahA1ChiExtSnfSystem" in out


# -----------------------------------------------------------------------------
# 7. Ring-Topology External CHI-E Coherence Proof (ExposeCoherentPeer Ring <-> ExposeRnf)
# -----------------------------------------------------------------------------


def test_dual_cluster_external_chi_e_ring_coherence_real_rtl(tmp_path: Path) -> None:
    """Two real DitDahA1 clusters (Ring ICN ExposeCoherentPeer <-> ExposeRnf) exchange dirty cache lines."""
    sv_dir = _lower_syntheke_sv("dual-cluster-ring", "DitDahA1ChiDualClusterRing", tmp_path / "dual_ring_elab")

    asm = r"""
.globl _start
_start:
    csrr t0, mhartid
    li t1, 4
    beq t0, t1, hart4_entry

hart0_entry:
    li s0, 0x2000
    li t1, 0x2222333344445555
    sd t1, 0(s0)
    fence rw, rw
    li s1, 0x2080
    li t2, 1
    sd t2, 0(s1)
    fence rw, rw

    li s2, 0x20c0
1:
    ld t3, 0(s2)
    beqz t3, 1b
    fence rw, rw

    ld t4, 0(s0)
    li s3, 0x2100
    sd t4, 8(s3)
    li t5, 0x2222333344445655
    bne t4, t5, fail
    li t6, 0xc04e501dcafebabe
    sd t6, 0(s3)
    fence rw, rw
    li t2, 1
    li t3, 12
2:
    slli t1, t2, 15
    add t1, t1, s3
    sd zero, 0(t1)
    addi t2, t2, 1
    blt t2, t3, 2b
    fence rw, rw
3:
    j 3b

fail:
    j 3b

hart4_entry:
    li s1, 0x2080
1:
    ld t1, 0(s1)
    beqz t1, 1b
    fence rw, rw
    li s0, 0x2000
    ld t2, 0(s0)
    addi t2, t2, 0x100
    sd t2, 0(s0)
    fence rw, rw
    li s2, 0x20c0
    li t3, 1
    sd t3, 0(s2)
    fence rw, rw
2:
    j 2b
"""
    bin_path = _assemble_rv64(asm, tmp_path, "dual_ring_coh")
    check_code = """
      assert(rd64(mem, 0x2108ULL) == 0x2222333344445655ULL && "Ring external CHI-E dirty cache-line mismatch");
      assert(!dut->peerStatus_trap && !dut->rnfStatus_trap);
"""
    out = _compile_and_run_verilator(
        sv_dir,
        "DitDahA1ChiDualClusterRing",
        _axi5_ram_tb_cpp("DitDahA1ChiDualClusterRing", bin_path, 0x2100, check_code),
        tmp_path / "sim_dual_ring",
    )
    assert "PASS DitDahA1ChiDualClusterRing" in out


# -----------------------------------------------------------------------------
# 8. Platform Bridge AXI5 Atomic-to-MMIO/CLINT SLVERR Interception (Zero Deadlock)
# -----------------------------------------------------------------------------


def test_axi5_platform_bridge_atomic_mmio_clint_slverr(tmp_path: Path) -> None:
    """Atomics targeting split MMIO or local CLINT drain locally and reply SLVERR without forwarding."""
    cfg_path = tmp_path / "plat_cfg.json"
    out_cfg = tmp_path / "plat_resolved.json"
    cfg = {
        "hartCount": 1,
        "physicalAddressBits": 48,
        "iCacheBytes": 8192,
        "dCacheBytes": 8192,
        "dCacheWays": 2,
        "dCacheRefillBytes": 64,
        "dCacheWriteback": True,
        "l2CacheBytes": 131072,
        "clusterInterconnect": True,
        "chiInterconnect": True,
        "chiTopology": "Crossbar",
        "chiPipelineStages": 1,
        "chiLCreditDepth": 4,
        "externalAxi5": True,
        "axi5Atomic": True,
        "axi5Wakeup": True,
        "axi5Poison": True,
        "enableSplitMmioAxi": True,
        "enableInterrupts": True,
        "localInterruptBase": "33554432",
        "coherentDataBits": 256,
        "axiDataBits": 128,
        "virtualAddressBits": 0,
        "pmpEntries": 0,
        "enableM": True,
        "enableA": True,
        "enableCounters": False,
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
            {
                "base": "268435456",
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
    cfg_path.write_text(json.dumps(cfg))
    subprocess.run(
        ["configure-ditdah-a1", "--rtl", "--config", str(cfg_path), "--output", str(out_cfg)],
        cwd=REPO_ROOT,
        check=True,
        capture_output=True,
        text=True,
    )
    resolved_param = json.loads(out_cfg.read_text())["parameters"]
    sv_dir = elaborate_zaozi_unit(
        generator="DitDahA1AxiPlatformBridge",
        param_dict=resolved_param,
        out_dir=tmp_path / "plat_bridge_sv",
        formal_layers=False,
    )
    cpp = r"""
#include <cassert>
#include <cstdint>
#include <cstdio>
#include "VDitDahA1AxiPlatformBridge.h"
#include "verilated.h"

static void tick(VDitDahA1AxiPlatformBridge& d) {
  d.clock = 0; d.eval();
  assert(!d.mmioAxi_aw_valid && "Atomic AW must never be forwarded to mmioAxi");
  assert(!d.mmioAxi_w_valid && "Atomic W must never be forwarded to mmioAxi");
  assert(!d.axi5_aw_valid && "Non-RAM atomic AW must never reach main axi5");
  d.clock = 1; d.eval();
}

int main(int argc, char** argv) {
  Verilated::commandArgs(argc, argv);
  VDitDahA1AxiPlatformBridge d;
  d.reset = 1;
  d.timeTick = 0;
  d.upAxi5_ar_valid = 0; d.upAxi5_aw_valid = 0; d.upAxi5_w_valid = 0;
  d.upAxi5_r_ready = 1; d.upAxi5_b_ready = 1; d.upAxi5_awakeup = 0;
  d.axi5_ar_ready = 1; d.axi5_aw_ready = 1; d.axi5_w_ready = 1;
  d.axi5_r_valid = 0; d.axi5_b_valid = 0; d.axi5_r_bits_poison = 0;
  d.mmioAxi_ar_ready = 1; d.mmioAxi_aw_ready = 1; d.mmioAxi_w_ready = 1;
  d.mmioAxi_r_valid = 0; d.mmioAxi_b_valid = 0;
  for (int i = 0; i < 6; ++i) { d.clock = 0; d.eval(); d.clock = 1; d.eval(); }
  d.reset = 0;

  struct Case { uint64_t addr; uint8_t atop; uint8_t len; bool expect_r; uint8_t id; };
  Case cases[] = {
    {0x10000000ULL, 0x10, 0, false, 0}, // AtomicStore to split MMIO
    {0x10000008ULL, 0x20, 0, true,  1}, // AtomicLoad  to split MMIO
    {0x02000000ULL, 0x30, 0, true,  0}, // AtomicSwap  to local CLINT
    {0x02000010ULL, 0x31, 1, true,  1}, // 2-beat AtomicCompare to local CLINT
  };
  for (const auto& c : cases) {
    d.upAxi5_awakeup = 1;
    d.upAxi5_aw_valid = 1;
    d.upAxi5_aw_bits_id = c.id;
    d.upAxi5_aw_bits_addr = c.addr;
    d.upAxi5_aw_bits_len = c.len;
    d.upAxi5_aw_bits_size = 3;
    d.upAxi5_aw_bits_burst = 1;
    d.upAxi5_aw_bits_lock = 0;
    d.upAxi5_aw_bits_cache = 0;
    d.upAxi5_aw_bits_prot = 1;
    d.upAxi5_aw_bits_qos = 0;
    d.upAxi5_aw_bits_region = 0;
    d.upAxi5_aw_bits_atop = c.atop;
    int guard = 0;
    while (true) {
      d.clock = 0; d.eval();
      bool fired = d.upAxi5_aw_ready != 0;
      assert(!d.mmioAxi_aw_valid && !d.axi5_aw_valid);
      d.clock = 1; d.eval();
      if (fired) break;
      assert(++guard < 32);
    }
    d.upAxi5_aw_valid = 0;
    for (int b = 0; b <= c.len; ++b) {
      d.upAxi5_w_valid = 1;
      d.upAxi5_w_bits_strb = 0xff;
      d.upAxi5_w_bits_last = (b == c.len) ? 1 : 0;
      d.upAxi5_w_bits_poison = 0;
      guard = 0;
      while (true) {
        d.clock = 0; d.eval();
        bool fired = d.upAxi5_w_ready != 0;
        assert(!d.mmioAxi_w_valid && !d.axi5_w_valid);
        d.clock = 1; d.eval();
        if (fired) break;
        assert(++guard < 32);
      }
    }
    d.upAxi5_w_valid = 0;
    bool got_b = false, got_r = !c.expect_r;
    for (int cyc = 0; cyc < 40 && !(got_b && got_r); ++cyc) {
      d.clock = 0; d.eval();
      assert(!d.mmioAxi_aw_valid && !d.mmioAxi_w_valid && !d.axi5_aw_valid);
      if (d.upAxi5_b_valid) {
        assert(!got_b && d.upAxi5_b_bits_id == c.id && d.upAxi5_b_bits_resp == 2);
        got_b = true;
      }
      if (d.upAxi5_r_valid) {
        assert(!got_r && d.upAxi5_r_bits_id == c.id && d.upAxi5_r_bits_resp == 2 && d.upAxi5_r_bits_last == 1);
        got_r = true;
      }
      d.clock = 1; d.eval();
    }
    assert(got_b && got_r && "Expected SLVERR B (+ R when atomic returns data)");
    d.upAxi5_awakeup = 0;
    tick(d);
    assert(d.idle && "Platform bridge must return to idle after intercepted atomic");
  }

  // Confirm normal CLINT read works cleanly right after intercepted atomics (zero deadlock)
  d.upAxi5_awakeup = 1;
  d.upAxi5_ar_valid = 1;
  d.upAxi5_ar_bits_id = 0;
  d.upAxi5_ar_bits_addr = 0x02000000ULL;
  d.upAxi5_ar_bits_len = 0;
  d.upAxi5_ar_bits_size = 2;
  d.upAxi5_ar_bits_burst = 1;
  d.upAxi5_ar_bits_prot = 1;
  int guard = 0;
  while (true) {
    d.clock = 0; d.eval();
    bool fired = d.upAxi5_ar_ready != 0;
    d.clock = 1; d.eval();
    if (fired) break;
    assert(++guard < 32);
  }
  d.upAxi5_ar_valid = 0;
  bool got_clint_r = false;
  for (int cyc = 0; cyc < 40 && !got_clint_r; ++cyc) {
    d.clock = 0; d.eval();
    if (d.upAxi5_r_valid) {
      assert(d.upAxi5_r_bits_resp == 0 && d.upAxi5_r_bits_last == 1);
      got_clint_r = true;
    }
    d.clock = 1; d.eval();
  }
  assert(got_clint_r);
  std::printf("PASS DitDahA1AxiPlatformBridge atomic MMIO/CLINT SLVERR\n");
  return 0;
}
"""
    out = _compile_and_run_verilator(
        sv_dir,
        "DitDahA1AxiPlatformBridge",
        cpp,
        tmp_path / "sim_plat_bridge",
    )
    assert "PASS DitDahA1AxiPlatformBridge atomic MMIO/CLINT SLVERR" in out
