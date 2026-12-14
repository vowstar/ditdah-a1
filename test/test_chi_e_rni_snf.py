#!/usr/bin/env python3
# SPDX-FileCopyrightText: 2026 Huang Rui <vowstar@gmail.com>
# SPDX-License-Identifier: MIT
"""Elaboration, lint, SBY formal, and cycle-accurate Verilator tests for CHI-E RN-I & SN-F bridges."""

from __future__ import annotations

import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile

import pytest

REPO_ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(REPO_ROOT / "formal" / "chi_link"))
sys.path.insert(0, str(REPO_ROOT / "formal" / "chi_rni_snf"))
from chi_link_sby import elaborate_zaozi_unit, verilator_lint_rtl  # noqa: E402
from chi_rni_snf_sby import (  # noqa: E402
    DEFAULT_RNI_PARAM,
    DEFAULT_SNF_PARAM,
    pure_rtl_param,
    run_chi_rni_snf_sby,
)

STAGED_ROOT = Path(tempfile.gettempdir()) / "ditdah-chi-rni-snf"


def _ensure_staged_sv(work_dir: Path) -> tuple[Path, Path, Path]:
    rni_sv = work_dir / "rni_default" / "sv"
    snf_sv = work_dir / "snf_default" / "sv"
    snf_ewa_sv = work_dir / "snf_ewa" / "sv"
    if not (rni_sv / "DitDahA1ChiRniDmaBridge.sv").is_file():
        rni_sv = elaborate_zaozi_unit(
            generator="DitDahA1ChiRniDmaBridge",
            param_dict=pure_rtl_param(DEFAULT_RNI_PARAM),
            out_dir=work_dir / "rni_default",
            formal_layers=False,
        )
    if not (snf_sv / "DitDahA1ChiSnfAxiBridge.sv").is_file():
        snf_sv = elaborate_zaozi_unit(
            generator="DitDahA1ChiSnfAxiBridge",
            param_dict=pure_rtl_param(DEFAULT_SNF_PARAM),
            out_dir=work_dir / "snf_default",
            formal_layers=False,
        )
    if not (snf_ewa_sv / "DitDahA1ChiSnfAxiBridge.sv").is_file():
        snf_ewa_sv = elaborate_zaozi_unit(
            generator="DitDahA1ChiSnfAxiBridge",
            param_dict=pure_rtl_param(dict(DEFAULT_SNF_PARAM, enableEarlyWriteAck=True)),
            out_dir=work_dir / "snf_ewa",
            formal_layers=False,
        )
    return rni_sv, snf_sv, snf_ewa_sv


def _build_and_run_verilator(sv_path: Path, top: str, cpp_source: str, build_dir: Path) -> str:
    if build_dir.exists():
        shutil.rmtree(build_dir)
    build_dir.mkdir(parents=True)
    cpp_path = build_dir / "sim_main.cpp"
    cpp_path.write_text(cpp_source)
    obj_dir = build_dir / "obj_dir"
    jobs = str(min(4, os.cpu_count() or 2))
    subprocess.run(
        [
            "verilator",
            "--cc",
            "--exe",
            "--build",
            "--x-assign", "fast",
            "--x-initial", "fast",
            "-O1",
            "-CFLAGS", "-O1 -std=c++17",
            "-j", jobs,
            "--build-jobs", jobs,
            "-Wno-UNUSEDSIGNAL",
            "--top-module", top,
            "--Mdir", str(obj_dir),
            str(sv_path),
            str(cpp_path),
        ],
        check=True,
    )
    exe = obj_dir / f"V{top}"
    proc = subprocess.run([str(exe)], capture_output=True, text=True, check=True)
    return proc.stdout


CHI_CODEC_CPP = r"""
#include <array>
#include <cassert>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <deque>
#include <map>
#include <vector>
#include "verilated.h"

// Bit-exact CHI-E flit field helpers (nodeIdBits=7, txnIdBits=12, addrBits=48, dataBits=256)
static inline uint64_t get_bits(const uint32_t* w, int lsb, int width) {
  uint64_t val = 0;
  for (int i = 0; i < width; ++i) {
    int bit = lsb + i;
    uint32_t b = (w[bit / 32] >> (bit % 32)) & 1u;
    val |= (uint64_t(b) << i);
  }
  return val;
}

static inline void set_bits(uint32_t* w, int lsb, int width, uint64_t val) {
  for (int i = 0; i < width; ++i) {
    int bit = lsb + i;
    if ((val >> i) & 1ULL) w[bit / 32] |= (1u << (bit % 32));
    else                   w[bit / 32] &= ~(1u << (bit % 32));
  }
}

struct ReqFields {
  uint8_t qos, tgtId, srcId, returnNid, opcode, size, order, pCrdType, memAttr, lpid, groupIdExt, tagOp;
  uint16_t txnId, returnTxnId;
  uint64_t addr;
  bool stashNidValid, ns, likelyShared, allowRetry, snpAttr, excl, expCompAck, traceTag;
};

static ReqFields unpack_req(const uint32_t* w) {
  ReqFields r{};
  r.qos           = get_bits(w, 0, 4);
  r.tgtId         = get_bits(w, 4, 7);
  r.srcId         = get_bits(w, 11, 7);
  r.txnId         = get_bits(w, 18, 12);
  r.returnNid     = get_bits(w, 30, 7);
  r.stashNidValid = get_bits(w, 37, 1);
  r.returnTxnId   = get_bits(w, 38, 12);
  r.opcode        = get_bits(w, 50, 7);
  r.size          = get_bits(w, 57, 3);
  r.addr          = get_bits(w, 60, 48);
  r.ns            = get_bits(w, 108, 1);
  r.likelyShared  = get_bits(w, 109, 1);
  r.allowRetry    = get_bits(w, 110, 1);
  r.order         = get_bits(w, 111, 2);
  r.pCrdType      = get_bits(w, 113, 4);
  r.memAttr       = get_bits(w, 117, 4);
  r.snpAttr       = get_bits(w, 121, 1);
  r.lpid          = get_bits(w, 122, 5);
  r.groupIdExt    = get_bits(w, 127, 3);
  r.excl          = get_bits(w, 130, 1);
  r.expCompAck    = get_bits(w, 131, 1);
  r.tagOp         = get_bits(w, 132, 2);
  r.traceTag      = get_bits(w, 134, 1);
  return r;
}

static void pack_req(uint32_t* w, const ReqFields& r) {
  std::memset(w, 0, 5 * sizeof(uint32_t));
  set_bits(w, 0, 4, r.qos);
  set_bits(w, 4, 7, r.tgtId);
  set_bits(w, 11, 7, r.srcId);
  set_bits(w, 18, 12, r.txnId);
  set_bits(w, 30, 7, r.returnNid);
  set_bits(w, 37, 1, r.stashNidValid);
  set_bits(w, 38, 12, r.returnTxnId);
  set_bits(w, 50, 7, r.opcode);
  set_bits(w, 57, 3, r.size);
  set_bits(w, 60, 48, r.addr);
  set_bits(w, 108, 1, r.ns);
  set_bits(w, 109, 1, r.likelyShared);
  set_bits(w, 110, 1, r.allowRetry);
  set_bits(w, 111, 2, r.order);
  set_bits(w, 113, 4, r.pCrdType);
  set_bits(w, 117, 4, r.memAttr);
  set_bits(w, 121, 1, r.snpAttr);
  set_bits(w, 122, 5, r.lpid);
  set_bits(w, 127, 3, r.groupIdExt);
  set_bits(w, 130, 1, r.excl);
  set_bits(w, 131, 1, r.expCompAck);
  set_bits(w, 132, 2, r.tagOp);
  set_bits(w, 134, 1, r.traceTag);
}

struct RspFields {
  uint8_t qos, tgtId, srcId, opcode, respErr, resp, fwdState, cBusy, pCrdType, tagOp;
  uint16_t txnId, dbid;
  bool traceTag;
};

static RspFields unpack_rsp(const uint32_t* w) {
  RspFields r{};
  r.qos      = get_bits(w, 0, 4);
  r.tgtId    = get_bits(w, 4, 7);
  r.srcId    = get_bits(w, 11, 7);
  r.txnId    = get_bits(w, 18, 12);
  r.opcode   = get_bits(w, 30, 5);
  r.respErr  = get_bits(w, 35, 2);
  r.resp     = get_bits(w, 37, 3);
  r.fwdState = get_bits(w, 40, 3);
  r.cBusy    = get_bits(w, 43, 3);
  r.dbid     = get_bits(w, 46, 12);
  r.pCrdType = get_bits(w, 58, 4);
  r.tagOp    = get_bits(w, 62, 2);
  r.traceTag = get_bits(w, 64, 1);
  return r;
}

static void pack_rsp(uint32_t* w, const RspFields& r) {
  std::memset(w, 0, 3 * sizeof(uint32_t));
  set_bits(w, 0, 4, r.qos);
  set_bits(w, 4, 7, r.tgtId);
  set_bits(w, 11, 7, r.srcId);
  set_bits(w, 18, 12, r.txnId);
  set_bits(w, 30, 5, r.opcode);
  set_bits(w, 35, 2, r.respErr);
  set_bits(w, 37, 3, r.resp);
  set_bits(w, 40, 3, r.fwdState);
  set_bits(w, 43, 3, r.cBusy);
  set_bits(w, 46, 12, r.dbid);
  set_bits(w, 58, 4, r.pCrdType);
  set_bits(w, 62, 2, r.tagOp);
  set_bits(w, 64, 1, r.traceTag);
}

struct DatFields {
  uint8_t qos, tgtId, srcId, homeNid, opcode, respErr, resp, dataSource, cBusy, ccid, dataId, tagOp, tag, tu;
  uint16_t txnId, dbid;
  bool traceTag;
  uint32_t be;
  std::array<uint64_t, 4> data;
};

static DatFields unpack_dat(const uint32_t* w) {
  DatFields d{};
  d.qos        = get_bits(w, 0, 4);
  d.tgtId      = get_bits(w, 4, 7);
  d.srcId      = get_bits(w, 11, 7);
  d.txnId      = get_bits(w, 18, 12);
  d.homeNid    = get_bits(w, 30, 7);
  d.opcode     = get_bits(w, 37, 4);
  d.respErr    = get_bits(w, 41, 2);
  d.resp       = get_bits(w, 43, 3);
  d.dataSource = get_bits(w, 46, 4);
  d.cBusy      = get_bits(w, 50, 3);
  d.dbid       = get_bits(w, 53, 12);
  d.ccid       = get_bits(w, 65, 2);
  d.dataId     = get_bits(w, 67, 2);
  d.tagOp      = get_bits(w, 69, 2);
  d.tag        = get_bits(w, 71, 8);
  d.tu         = get_bits(w, 79, 2);
  d.traceTag   = get_bits(w, 81, 1);
  d.be         = uint32_t(get_bits(w, 82, 32));
  for (int i = 0; i < 4; ++i) d.data[i] = get_bits(w, 114 + i * 64, 64);
  return d;
}

static void pack_dat(uint32_t* w, const DatFields& d) {
  std::memset(w, 0, 12 * sizeof(uint32_t));
  set_bits(w, 0, 4, d.qos);
  set_bits(w, 4, 7, d.tgtId);
  set_bits(w, 11, 7, d.srcId);
  set_bits(w, 18, 12, d.txnId);
  set_bits(w, 30, 7, d.homeNid);
  set_bits(w, 37, 4, d.opcode);
  set_bits(w, 41, 2, d.respErr);
  set_bits(w, 43, 3, d.resp);
  set_bits(w, 46, 4, d.dataSource);
  set_bits(w, 50, 3, d.cBusy);
  set_bits(w, 53, 12, d.dbid);
  set_bits(w, 65, 2, d.ccid);
  set_bits(w, 67, 2, d.dataId);
  set_bits(w, 69, 2, d.tagOp);
  set_bits(w, 71, 8, d.tag);
  set_bits(w, 79, 2, d.tu);
  set_bits(w, 81, 1, d.traceTag);
  set_bits(w, 82, 32, d.be);
  for (int i = 0; i < 4; ++i) set_bits(w, 114 + i * 64, 64, d.data[i]);
}
"""

RNI_SIM_CPP = (
    '#include "VDitDahA1ChiRniDmaBridge.h"\n'
    + CHI_CODEC_CPP
    + r"""
struct RniHarness {
  VDitDahA1ChiRniDmaBridge dut;
  uint64_t cyc = 0;
  int peerTxReqCred = 0, peerTxRspCred = 0, peerTxDatCred = 0;
  int peerRxRspCred = 0, peerRxDatCred = 0;
  bool prevTxReqPend = false, prevTxRspPend = false, prevTxDatPend = false;

  std::deque<ReqFields> capturedReqs;
  std::deque<DatFields> capturedWrDats;
  std::deque<RspFields> sendRspQ;
  std::deque<DatFields> sendDatQ;

  void reset() {
    std::memset(&dut.dmaAxi_w_bits_data, 0, sizeof(dut.dmaAxi_w_bits_data));
    std::memset(&dut.chi_rxRsp_flit, 0, sizeof(dut.chi_rxRsp_flit));
    std::memset(&dut.chi_rxDat_flit, 0, sizeof(dut.chi_rxDat_flit));
    dut.reset_reset = 1;
    dut.txEnable = 0;
    dut.dmaAxi_aw_valid = 0;
    dut.dmaAxi_w_valid = 0;
    dut.dmaAxi_b_ready = 1;
    dut.dmaAxi_ar_valid = 0;
    dut.dmaAxi_r_ready = 1;
    dut.chi_rxSActive = 0;
    dut.chi_txLinkActiveAck = 0;
    dut.chi_rxLinkActiveReq = 0;
    dut.chi_txReq_lcrdv = 0;
    dut.chi_txRsp_lcrdv = 0;
    dut.chi_txDat_lcrdv = 0;
    dut.chi_rxRsp_flitPend = 0;
    dut.chi_rxRsp_flitV = 0;
    dut.chi_rxDat_flitPend = 0;
    dut.chi_rxDat_flitV = 0;
    for (int i = 0; i < 4; ++i) tick_raw();
    dut.reset_reset = 0;
  }

  void tick_raw() {
    dut.clock_clock = 0; dut.eval();
    dut.clock_clock = 1; dut.eval();
    ++cyc;
  }

  void step(bool link_up = true) {
    // Check strict FLITPEND-before-FLITV on RN-I TX channels
    if (dut.chi_txReq_flitV) assert(prevTxReqPend && "RN-I txReq FLITV without prior FLITPEND");
    if (dut.chi_txRsp_flitV) assert(prevTxRspPend && "RN-I txRsp FLITV without prior FLITPEND");
    if (dut.chi_txDat_flitV) assert(prevTxDatPend && "RN-I txDat FLITV without prior FLITPEND");

    // Capture outgoing RN-I flits & track credits
    if (dut.chi_txReq_flitV) {
      assert(peerTxReqCred > 0);
      peerTxReqCred--;
      ReqFields r = unpack_req(dut.chi_txReq_flit.m_storage);
      if (r.opcode != 0) capturedReqs.push_back(r);
    }
    if (dut.chi_txRsp_flitV) {
      assert(peerTxRspCred > 0);
      peerTxRspCred--;
    }
    if (dut.chi_txDat_flitV) {
      assert(peerTxDatCred > 0);
      peerTxDatCred--;
      DatFields d = unpack_dat(dut.chi_txDat_flit.m_storage);
      if (d.opcode != 0) capturedWrDats.push_back(d);
    }

    // Track RX L-Credits granted by RN-I
    if (dut.chi_rxRsp_lcrdv) peerRxRspCred++;
    if (dut.chi_rxDat_lcrdv) peerRxDatCred++;

    // Record current FLITPEND for next-cycle check
    prevTxReqPend = dut.chi_txReq_flitPend;
    prevTxRspPend = dut.chi_txRsp_flitPend;
    prevTxDatPend = dut.chi_txDat_flitPend;

    // Peer link handshake
    if (dut.chi_txLinkActiveReq) {
      dut.chi_txLinkActiveAck = 1;
    } else if (peerTxReqCred == 0 && peerTxRspCred == 0 && peerTxDatCred == 0) {
      dut.chi_txLinkActiveAck = 0;
    }
    dut.chi_rxLinkActiveReq = link_up ? 1 : 0;
    dut.chi_rxSActive = link_up ? 1 : 0;

    // Grant TX credits up to depth 4 while in RUN
    bool txRun = dut.chi_txLinkActiveReq && dut.chi_txLinkActiveAck;
    dut.chi_txReq_lcrdv = (txRun && peerTxReqCred < 4) ? 1 : 0;
    dut.chi_txRsp_lcrdv = (txRun && peerTxRspCred < 2) ? 1 : 0;
    dut.chi_txDat_lcrdv = (txRun && peerTxDatCred < 4) ? 1 : 0;
    if (dut.chi_txReq_lcrdv) peerTxReqCred++;
    if (dut.chi_txRsp_lcrdv) peerTxRspCred++;
    if (dut.chi_txDat_lcrdv) peerTxDatCred++;

    // Drive queued RX RSP / RX DAT flits into RN-I
    if (!sendRspQ.empty() && peerRxRspCred > 0 && dut.chi_rxLinkActiveAck) {
      dut.chi_rxRsp_flitPend = 1;
      dut.chi_rxRsp_flitV = 1;
      pack_rsp(dut.chi_rxRsp_flit.m_storage, sendRspQ.front());
      sendRspQ.pop_front();
      peerRxRspCred--;
    } else if (!link_up && peerRxRspCred > 0) {
      dut.chi_rxRsp_flitPend = 1;
      dut.chi_rxRsp_flitV = 1;
      std::memset(dut.chi_rxRsp_flit.m_storage, 0, 3 * sizeof(uint32_t));
      peerRxRspCred--;
    } else {
      dut.chi_rxRsp_flitPend = !sendRspQ.empty() ? 1 : 0;
      dut.chi_rxRsp_flitV = 0;
    }

    if (!sendDatQ.empty() && peerRxDatCred > 0 && dut.chi_rxLinkActiveAck) {
      dut.chi_rxDat_flitPend = 1;
      dut.chi_rxDat_flitV = 1;
      pack_dat(dut.chi_rxDat_flit.m_storage, sendDatQ.front());
      sendDatQ.pop_front();
      peerRxDatCred--;
    } else if (!link_up && peerRxDatCred > 0) {
      dut.chi_rxDat_flitPend = 1;
      dut.chi_rxDat_flitV = 1;
      std::memset(dut.chi_rxDat_flit.m_storage, 0, 12 * sizeof(uint32_t));
      peerRxDatCred--;
    } else {
      dut.chi_rxDat_flitPend = !sendDatQ.empty() ? 1 : 0;
      dut.chi_rxDat_flitV = 0;
    }

    tick_raw();
  }

  void activate() {
    dut.txEnable = 1;
    for (int i = 0; i < 12; ++i) step(true);
    assert(dut.chi_txLinkActiveReq && dut.chi_txLinkActiveAck && dut.chi_rxLinkActiveAck);
    assert(peerTxReqCred >= 4 && peerTxDatCred >= 4 && peerRxRspCred >= 4 && peerRxDatCred >= 4);
  }

  void send_ar(uint8_t id, uint64_t addr, uint8_t len, uint8_t size, uint8_t burst, uint8_t cache) {
    dut.dmaAxi_ar_valid = 1;
    dut.dmaAxi_ar_bits_id = id;
    dut.dmaAxi_ar_bits_addr = addr;
    dut.dmaAxi_ar_bits_len = len;
    dut.dmaAxi_ar_bits_size = size;
    dut.dmaAxi_ar_bits_burst = burst;
    dut.dmaAxi_ar_bits_cache = cache;
    dut.dmaAxi_ar_bits_prot = 2; // NS=1
    dut.dmaAxi_ar_bits_qos = 3;
    int guard = 0;
    while (!dut.dmaAxi_ar_ready) { step(); assert(++guard < 200); }
    step();
    dut.dmaAxi_ar_valid = 0;
  }

  void send_aw_w(uint8_t id, uint64_t addr, uint8_t len, uint8_t size, uint8_t burst, uint8_t cache,
                 const std::vector<std::array<uint64_t, 2>>& beats, const std::vector<uint16_t>& strbs) {
    dut.dmaAxi_aw_valid = 1;
    dut.dmaAxi_aw_bits_id = id;
    dut.dmaAxi_aw_bits_addr = addr;
    dut.dmaAxi_aw_bits_len = len;
    dut.dmaAxi_aw_bits_size = size;
    dut.dmaAxi_aw_bits_burst = burst;
    dut.dmaAxi_aw_bits_cache = cache;
    dut.dmaAxi_aw_bits_prot = 2;
    dut.dmaAxi_aw_bits_qos = 5;
    int guard = 0;
    while (!dut.dmaAxi_aw_ready) { step(); assert(++guard < 200); }
    step();
    dut.dmaAxi_aw_valid = 0;
    for (size_t i = 0; i < beats.size(); ++i) {
      dut.dmaAxi_w_valid = 1;
      dut.dmaAxi_w_bits_data[0] = uint32_t(beats[i][0]);
      dut.dmaAxi_w_bits_data[1] = uint32_t(beats[i][0] >> 32);
      dut.dmaAxi_w_bits_data[2] = uint32_t(beats[i][1]);
      dut.dmaAxi_w_bits_data[3] = uint32_t(beats[i][1] >> 32);
      dut.dmaAxi_w_bits_strb = strbs[i];
      dut.dmaAxi_w_bits_last = (i + 1 == beats.size()) ? 1 : 0;
      guard = 0;
      while (!dut.dmaAxi_w_ready) { step(); assert(++guard < 200); }
      step();
    }
    dut.dmaAxi_w_valid = 0;
  }
};

int main() {
  RniHarness h;
  h.reset();
  h.activate();

  // 1. Coherent Cacheable DMA Read -> ReadOnce (0x03), OOO CompData (DataID=10 then 00)
  h.send_ar(1, 0x80001000ULL, 3, 4, 1, 0xF); // 4 beats x 16B = 64B, Normal Cacheable
  for (int i = 0; i < 20 && h.capturedReqs.empty(); ++i) h.step();
  assert(h.capturedReqs.size() == 1);
  ReqFields r1 = h.capturedReqs.front(); h.capturedReqs.pop_front();
  assert(r1.opcode == 0x03 && "Expected ReadOnce (0x03)");
  assert(r1.snpAttr == true && r1.memAttr == 0x5 && r1.size == 6 && r1.addr == 0x80001000ULL);
  assert(r1.srcId == 8 && r1.tgtId == 2 && r1.allowRetry == true && r1.qos == 3);

  // Return CompData beat 1 (DataID=10) BEFORE beat 0 (DataID=00)
  DatFields d_hi{}, d_lo{};
  d_hi.tgtId = 8; d_hi.srcId = 16; d_hi.txnId = r1.txnId; d_hi.homeNid = 2; d_hi.opcode = 0x4; d_hi.resp = 2; d_hi.dataId = 2;
  d_hi.data = {0x4444444444444444ULL, 0x5555555555555555ULL, 0x6666666666666666ULL, 0x7777777777777777ULL};
  d_lo.tgtId = 8; d_lo.srcId = 16; d_lo.txnId = r1.txnId; d_lo.homeNid = 2; d_lo.opcode = 0x4; d_lo.resp = 2; d_lo.dataId = 0;
  d_lo.data = {0x0000000011111111ULL, 0x1111111122222222ULL, 0x2222222233333333ULL, 0x3333333344444444ULL};
  h.sendDatQ.push_back(d_hi);
  h.sendDatQ.push_back(d_lo);

  std::vector<std::array<uint64_t, 2>> rbeats;
  for (int i = 0; i < 40 && rbeats.size() < 4; ++i) {
    if (h.dut.dmaAxi_r_valid && h.dut.dmaAxi_r_ready) {
      assert(h.dut.dmaAxi_r_bits_id == 1 && h.dut.dmaAxi_r_bits_resp == 0);
      uint64_t w0 = uint64_t(h.dut.dmaAxi_r_bits_data[0]) | (uint64_t(h.dut.dmaAxi_r_bits_data[1]) << 32);
      uint64_t w1 = uint64_t(h.dut.dmaAxi_r_bits_data[2]) | (uint64_t(h.dut.dmaAxi_r_bits_data[3]) << 32);
      rbeats.push_back({w0, w1});
      assert(h.dut.dmaAxi_r_bits_last == (rbeats.size() == 4));
    }
    h.step();
  }
  assert(rbeats.size() == 4);
  assert(rbeats[0][0] == d_lo.data[0] && rbeats[0][1] == d_lo.data[1]);
  assert(rbeats[1][0] == d_lo.data[2] && rbeats[1][1] == d_lo.data[3]);
  assert(rbeats[2][0] == d_hi.data[0] && rbeats[2][1] == d_hi.data[1]);
  assert(rbeats[3][0] == d_hi.data[2] && rbeats[3][1] == d_hi.data[3]);

  // 2. Non-Cacheable Device Read -> ReadNoSnp (0x04), snpAttr=0, order=EndpointOrder(3), waits for ReadReceipt!
  h.send_ar(2, 0x40000024ULL, 0, 2, 1, 0x0); // 4B Device read at offset 0x24 (upper 32B half)
  for (int i = 0; i < 20 && h.capturedReqs.empty(); ++i) h.step();
  assert(h.capturedReqs.size() == 1);
  ReqFields r2 = h.capturedReqs.front(); h.capturedReqs.pop_front();
  assert(r2.opcode == 0x04 && !r2.snpAttr && r2.memAttr == 0x2 && r2.order == 3 && r2.size == 2 && r2.addr == 0x40000024ULL);
  DatFields d_dev{};
  d_dev.tgtId = 8; d_dev.srcId = 2; d_dev.txnId = r2.txnId; d_dev.opcode = 0x4; d_dev.resp = 2; d_dev.dataId = 2;
  d_dev.data = {0xCAFEBABE12345678ULL, 0, 0, 0};
  h.sendDatQ.push_back(d_dev);
  // Ordered ReadNoSnp MUST NOT retire before ReadReceipt (0x08) arrives!
  for (int i = 0; i < 10; ++i) {
    assert(!h.dut.dmaAxi_r_valid && "Ordered ReadNoSnp retired before ReadReceipt!");
    h.step();
  }
  RspFields devRr{};
  devRr.tgtId = 8; devRr.srcId = 2; devRr.txnId = r2.txnId; devRr.opcode = 0x08; // ReadReceipt
  h.sendRspQ.push_back(devRr);
  bool gotDevR = false;
  for (int i = 0; i < 20 && !gotDevR; ++i) {
    if (h.dut.dmaAxi_r_valid) {
      assert(h.dut.dmaAxi_r_bits_id == 2 && h.dut.dmaAxi_r_bits_last && h.dut.dmaAxi_r_bits_resp == 0);
      uint64_t w0 = uint64_t(h.dut.dmaAxi_r_bits_data[0]) | (uint64_t(h.dut.dmaAxi_r_bits_data[1]) << 32);
      assert(w0 == 0xCAFEBABE12345678ULL);
      gotDevR = true;
    }
    h.step();
  }
  assert(gotDevR);

  // 2b. Multi-beat Device Write (2 x 4B beats at 0x40000010, 0x40000014):
  //     Verifies beat 0 keeps addr=0x40000010 (not corrupted to nextAddr), EndpointOrder=3, CCID=1, exact BE window!
  h.dut.dmaAxi_aw_valid = 1; h.dut.dmaAxi_aw_bits_id = 2; h.dut.dmaAxi_aw_bits_addr = 0x40000010ULL;
  h.dut.dmaAxi_aw_bits_len = 1; h.dut.dmaAxi_aw_bits_size = 2; h.dut.dmaAxi_aw_bits_burst = 1;
  h.dut.dmaAxi_aw_bits_cache = 0x0; h.dut.dmaAxi_aw_bits_prot = 2; h.dut.dmaAxi_aw_bits_qos = 5;
  while (!h.dut.dmaAxi_aw_ready) h.step();
  h.step();
  h.dut.dmaAxi_aw_valid = 0;
  // Beat 0 (last=0)
  h.dut.dmaAxi_w_valid = 1;
  h.dut.dmaAxi_w_bits_data[0] = 0x11223344u; h.dut.dmaAxi_w_bits_data[1] = 0; h.dut.dmaAxi_w_bits_data[2] = 0; h.dut.dmaAxi_w_bits_data[3] = 0;
  h.dut.dmaAxi_w_bits_strb = 0x000F; h.dut.dmaAxi_w_bits_last = 0;
  while (!h.dut.dmaAxi_w_ready) h.step();
  h.step();
  h.dut.dmaAxi_w_valid = 0;
  for (int i = 0; i < 20 && h.capturedReqs.empty(); ++i) h.step();
  assert(h.capturedReqs.size() == 1);
  ReqFields dw_b0 = h.capturedReqs.front(); h.capturedReqs.pop_front();
  assert(dw_b0.opcode == 0x1C && !dw_b0.snpAttr && dw_b0.memAttr == 0x2 && dw_b0.order == 3 && dw_b0.size == 2 && dw_b0.addr == 0x40000010ULL);
  RspFields dw_db0{}; dw_db0.tgtId = 8; dw_db0.srcId = 2; dw_db0.txnId = dw_b0.txnId; dw_db0.opcode = 0x05; dw_db0.dbid = 0x051;
  h.sendRspQ.push_back(dw_db0);
  for (int i = 0; i < 25 && h.capturedWrDats.empty(); ++i) h.step();
  assert(h.capturedWrDats.size() == 1);
  assert(h.capturedWrDats[0].txnId == 0x051 && h.capturedWrDats[0].dataId == 0 && h.capturedWrDats[0].ccid == 1 && h.capturedWrDats[0].be == 0x000F0000u);
  h.capturedWrDats.clear();
  // Beat 1 (last=1) accepted once beat 0 finishes on CHI
  h.dut.dmaAxi_w_valid = 1;
  h.dut.dmaAxi_w_bits_data[0] = 0; h.dut.dmaAxi_w_bits_data[1] = 0x55667788u; h.dut.dmaAxi_w_bits_data[2] = 0; h.dut.dmaAxi_w_bits_data[3] = 0;
  h.dut.dmaAxi_w_bits_strb = 0x00F0; h.dut.dmaAxi_w_bits_last = 1;
  int guardDevW = 0;
  while (!h.dut.dmaAxi_w_ready) { h.step(); assert(++guardDevW < 100); }
  h.step();
  h.dut.dmaAxi_w_valid = 0;
  for (int i = 0; i < 20 && h.capturedReqs.empty(); ++i) h.step();
  assert(h.capturedReqs.size() == 1);
  ReqFields dw_b1 = h.capturedReqs.front(); h.capturedReqs.pop_front();
  assert(dw_b1.opcode == 0x1C && dw_b1.order == 3 && dw_b1.size == 2 && dw_b1.addr == 0x40000014ULL);
  RspFields dw_db1{}; dw_db1.tgtId = 8; dw_db1.srcId = 2; dw_db1.txnId = dw_b1.txnId; dw_db1.opcode = 0x05; dw_db1.dbid = 0x052;
  h.sendRspQ.push_back(dw_db1);
  bool gotDevWrB = false;
  for (int i = 0; i < 25 && (h.capturedWrDats.empty() || !gotDevWrB); ++i) {
    if (h.dut.dmaAxi_b_valid) { assert(h.dut.dmaAxi_b_bits_id == 2 && h.dut.dmaAxi_b_bits_resp == 0); gotDevWrB = true; }
    h.step();
  }
  assert(gotDevWrB && h.capturedWrDats.size() == 1 && h.capturedWrDats[0].txnId == 0x052 && h.capturedWrDats[0].ccid == 1 && h.capturedWrDats[0].be == 0x00F00000u);
  h.capturedWrDats.clear();

  // 2c. Cacheable Non-Bufferable AXI (ARCACHE=0xE) must emit MemAttr=4'b0101 (never illegal 4'b0100!)
  h.send_ar(2, 0x80001040ULL, 0, 4, 1, 0xE);
  for (int i = 0; i < 20 && h.capturedReqs.empty(); ++i) h.step();
  ReqFields r2c = h.capturedReqs.front(); h.capturedReqs.pop_front();
  assert(r2c.opcode == 0x03 && r2c.snpAttr && r2c.memAttr == 0x5 && "Cacheable must never emit MemAttr=4'b0100!");
  DatFields d2c0{}, d2c1{};
  d2c0.tgtId = 8; d2c0.srcId = 2; d2c0.txnId = r2c.txnId; d2c0.opcode = 0x4; d2c0.resp = 2; d2c0.dataId = 0;
  d2c1.tgtId = 8; d2c1.srcId = 2; d2c1.txnId = r2c.txnId; d2c1.opcode = 0x4; d2c1.resp = 2; d2c1.dataId = 2;
  h.sendDatQ.push_back(d2c0); h.sendDatQ.push_back(d2c1);
  bool gotR2c = false;
  for (int i = 0; i < 20 && !gotR2c; ++i) { if (h.dut.dmaAxi_r_valid) gotR2c = true; h.step(); }
  assert(gotR2c);

  // 2d. Ordered request launch serialization: two Device reads -> 2nd REQ blocked until 1st gets ReadReceipt!
  h.send_ar(3, 0x40000000ULL, 0, 2, 1, 0x0);
  h.send_ar(4, 0x40000040ULL, 0, 2, 1, 0x0);
  for (int i = 0; i < 15; ++i) h.step();
  assert(h.capturedReqs.size() == 1 && "Second ordered REQ must not launch before first gets ReadReceipt!");
  ReqFields ro0 = h.capturedReqs.front(); h.capturedReqs.pop_front();
  RspFields rro0{}; rro0.tgtId = 8; rro0.srcId = 2; rro0.txnId = ro0.txnId; rro0.opcode = 0x08;
  h.sendRspQ.push_back(rro0);
  for (int i = 0; i < 15 && h.capturedReqs.empty(); ++i) h.step();
  assert(h.capturedReqs.size() == 1 && "Second ordered REQ should launch after first ReadReceipt!");
  ReqFields ro1 = h.capturedReqs.front(); h.capturedReqs.pop_front();
  RspFields rro1{}; rro1.tgtId = 8; rro1.srcId = 2; rro1.txnId = ro1.txnId; rro1.opcode = 0x08;
  h.sendRspQ.push_back(rro1);
  DatFields dro0{}, dro1{};
  dro0.tgtId = 8; dro0.srcId = 2; dro0.txnId = ro0.txnId; dro0.opcode = 0x4; dro0.resp = 2; dro0.dataId = 0;
  dro1.tgtId = 8; dro1.srcId = 2; dro1.txnId = ro1.txnId; dro1.opcode = 0x4; dro1.resp = 2; dro1.dataId = 0;
  h.sendDatQ.push_back(dro0); h.sendDatQ.push_back(dro1);
  int gotOrdR = 0;
  for (int i = 0; i < 25 && gotOrdR < 2; ++i) { if (h.dut.dmaAxi_r_valid) gotOrdR++; h.step(); }
  assert(gotOrdR == 2);

  // 3. Coherent Full Write -> WriteUniqueFull (0x19) + CompDBIDResp (0x05) -> 2-beat NonCopyBackWrData
  h.send_aw_w(3, 0x80002000ULL, 3, 4, 1, 0xF,
    {{0xA0ULL, 0xA1ULL}, {0xA2ULL, 0xA3ULL}, {0xA4ULL, 0xA5ULL}, {0xA6ULL, 0xA7ULL}},
    {0xFFFF, 0xFFFF, 0xFFFF, 0xFFFF});
  for (int i = 0; i < 20 && h.capturedReqs.empty(); ++i) h.step();
  assert(h.capturedReqs.size() == 1);
  ReqFields w1 = h.capturedReqs.front(); h.capturedReqs.pop_front();
  assert(w1.opcode == 0x19 && w1.snpAttr == true && w1.size == 6 && w1.addr == 0x80002000ULL);
  RspFields cdbid{};
  cdbid.tgtId = 8; cdbid.srcId = 2; cdbid.txnId = w1.txnId; cdbid.opcode = 0x05; cdbid.dbid = 0x123;
  h.sendRspQ.push_back(cdbid);
  bool gotB1 = false;
  for (int i = 0; i < 30 && (h.capturedWrDats.size() < 2 || !gotB1); ++i) {
    if (h.dut.dmaAxi_b_valid) { assert(h.dut.dmaAxi_b_bits_id == 3 && h.dut.dmaAxi_b_bits_resp == 0); gotB1 = true; }
    h.step();
  }
  assert(h.capturedWrDats.size() == 2 && gotB1);
  DatFields wd0 = h.capturedWrDats[0], wd1 = h.capturedWrDats[1];
  h.capturedWrDats.clear();
  assert(wd0.opcode == 0x3 && wd0.txnId == 0x123 && wd0.tgtId == 2 && wd0.dataId == 0 && wd0.be == 0xFFFFFFFFu);
  assert(wd1.opcode == 0x3 && wd1.txnId == 0x123 && wd1.tgtId == 2 && wd1.dataId == 2 && wd1.be == 0xFFFFFFFFu);
  assert(wd0.data[0] == 0xA0ULL && wd0.data[3] == 0xA3ULL && wd1.data[0] == 0xA4ULL && wd1.data[3] == 0xA7ULL);

  // 4. Coherent Partial Write -> WriteUniquePtl (0x18) + Split DBIDResp (0x06) then Comp (0x04)
  h.send_aw_w(4, 0x80003010ULL, 1, 4, 1, 0xF,
    {{0x1122334455667788ULL, 0x99AABBCCDDEEFF00ULL}, {0xDEADBEEFCAFEBABEULL, 0x0123456789ABCDEFULL}},
    {0x00FF, 0xFF00});
  for (int i = 0; i < 20 && h.capturedReqs.empty(); ++i) h.step();
  assert(h.capturedReqs.size() == 1);
  ReqFields w2 = h.capturedReqs.front(); h.capturedReqs.pop_front();
  assert(w2.opcode == 0x18 && w2.snpAttr == true && w2.size == 6 && w2.addr == 0x80003000ULL);
  RspFields dbidOnly{};
  dbidOnly.tgtId = 8; dbidOnly.srcId = 2; dbidOnly.txnId = w2.txnId; dbidOnly.opcode = 0x06; dbidOnly.dbid = 0x2A5;
  h.sendRspQ.push_back(dbidOnly);
  for (int i = 0; i < 20; ++i) {
    assert(!h.dut.dmaAxi_b_valid && "AXI B must NOT fire before Split Comp arrives!");
    h.step();
  }
  assert(h.capturedWrDats.size() == 2);
  DatFields wp0 = h.capturedWrDats[0], wp1 = h.capturedWrDats[1];
  h.capturedWrDats.clear();
  assert(wp0.opcode == 0x3 && wp0.txnId == 0x2A5 && wp0.dataId == 0 && wp0.ccid == 0 && wp0.be == 0x00FF0000u);
  assert(wp1.opcode == 0x3 && wp1.txnId == 0x2A5 && wp1.dataId == 2 && wp1.ccid == 0 && wp1.be == 0x0000FF00u);
  RspFields compOnly{};
  compOnly.tgtId = 8; compOnly.srcId = 2; compOnly.txnId = w2.txnId; compOnly.opcode = 0x04;
  h.sendRspQ.push_back(compOnly);
  bool gotB2 = false;
  for (int i = 0; i < 20 && !gotB2; ++i) {
    if (h.dut.dmaAxi_b_valid) { assert(h.dut.dmaAxi_b_bits_id == 4 && h.dut.dmaAxi_b_bits_resp == 0); gotB2 = true; }
    h.step();
  }
  assert(gotB2);

  // 5. Non-Cacheable Partial Write (WriteNoSnpPtl 0x1C) with REVERSE Split: Comp BEFORE DBIDResp
  h.send_aw_w(5, 0x80004000ULL, 0, 4, 1, 0x3, {{0x5555555555555555ULL, 0x6666666666666666ULL}}, {0x000F});
  for (int i = 0; i < 20 && h.capturedReqs.empty(); ++i) h.step();
  ReqFields w3 = h.capturedReqs.front(); h.capturedReqs.pop_front();
  assert(w3.opcode == 0x1C && !w3.snpAttr && w3.memAttr == 0x1);
  RspFields compFirst{}; compFirst.tgtId = 8; compFirst.srcId = 2; compFirst.txnId = w3.txnId; compFirst.opcode = 0x04;
  h.sendRspQ.push_back(compFirst);
  for (int i = 0; i < 10; ++i) { assert(!h.dut.dmaAxi_b_valid); h.step(); }
  RspFields dbidSecond{}; dbidSecond.tgtId = 8; dbidSecond.srcId = 2; dbidSecond.txnId = w3.txnId; dbidSecond.opcode = 0x06; dbidSecond.dbid = 0x333;
  h.sendRspQ.push_back(dbidSecond);
  bool gotB3 = false;
  for (int i = 0; i < 25 && (h.capturedWrDats.size() < 2 || !gotB3); ++i) {
    if (h.dut.dmaAxi_b_valid) { assert(h.dut.dmaAxi_b_bits_id == 5 && h.dut.dmaAxi_b_bits_resp == 0); gotB3 = true; }
    h.step();
  }
  assert(h.capturedWrDats.size() == 2 && gotB3 && h.capturedWrDats[0].txnId == 0x333 && h.capturedWrDats[0].be == 0x0000000Fu);
  h.capturedWrDats.clear();

  // 5b. Non-Cacheable Full Write (WriteNoSnpFull 0x1D)
  h.send_aw_w(5, 0x80004040ULL, 3, 4, 1, 0x3,
    {{0x10ULL, 0x11ULL}, {0x12ULL, 0x13ULL}, {0x14ULL, 0x15ULL}, {0x16ULL, 0x17ULL}},
    {0xFFFF, 0xFFFF, 0xFFFF, 0xFFFF});
  for (int i = 0; i < 20 && h.capturedReqs.empty(); ++i) h.step();
  ReqFields w3f = h.capturedReqs.front(); h.capturedReqs.pop_front();
  assert(w3f.opcode == 0x1D && !w3f.snpAttr && w3f.memAttr == 0x1 && w3f.size == 6);
  RspFields cdb3f{}; cdb3f.tgtId = 8; cdb3f.srcId = 2; cdb3f.txnId = w3f.txnId; cdb3f.opcode = 0x05; cdb3f.dbid = 0x344;
  h.sendRspQ.push_back(cdb3f);
  bool gotB3f = false;
  for (int i = 0; i < 25 && (h.capturedWrDats.size() < 2 || !gotB3f); ++i) {
    if (h.dut.dmaAxi_b_valid) { assert(h.dut.dmaAxi_b_bits_id == 5 && h.dut.dmaAxi_b_bits_resp == 0); gotB3f = true; }
    h.step();
  }
  assert(h.capturedWrDats.size() == 2 && gotB3f && h.capturedWrDats[0].be == 0xFFFFFFFFu && h.capturedWrDats[1].be == 0xFFFFFFFFu);
  h.capturedWrDats.clear();

  // 5c. Same-64B-Line Serialization (Write then Read to 0x80004080 -> Read REQ held until Write finishes)
  h.send_aw_w(2, 0x80004080ULL, 0, 4, 1, 0xF, {{0xB0ULL, 0xB1ULL}}, {0xFFFF});
  h.send_ar(3, 0x80004080ULL, 0, 4, 1, 0xF);
  for (int i = 0; i < 20; ++i) h.step();
  assert(h.capturedReqs.size() == 1 && h.capturedReqs.front().opcode == 0x18 && "Same-line Read must wait for older Write!");
  ReqFields wHaz = h.capturedReqs.front(); h.capturedReqs.pop_front();
  RspFields dbHaz{}; dbHaz.tgtId = 8; dbHaz.srcId = 2; dbHaz.txnId = wHaz.txnId; dbHaz.opcode = 0x05; dbHaz.dbid = 0x355;
  h.sendRspQ.push_back(dbHaz);
  bool gotBHaz = false;
  for (int i = 0; i < 30 && (h.capturedReqs.empty() || !gotBHaz); ++i) {
    if (h.dut.dmaAxi_b_valid) gotBHaz = true;
    h.step();
  }
  assert(gotBHaz && h.capturedReqs.size() == 1 && h.capturedReqs.front().opcode == 0x03);
  ReqFields rHaz = h.capturedReqs.front(); h.capturedReqs.pop_front();
  h.capturedWrDats.clear();
  DatFields rh0{}, rh1{};
  rh0.tgtId = 8; rh0.srcId = 2; rh0.txnId = rHaz.txnId; rh0.opcode = 0x4; rh0.resp = 2; rh0.dataId = 0;
  rh1.tgtId = 8; rh1.srcId = 2; rh1.txnId = rHaz.txnId; rh1.opcode = 0x4; rh1.resp = 2; rh1.dataId = 2;
  h.sendDatQ.push_back(rh0); h.sendDatQ.push_back(rh1);
  bool gotRHaz = false;
  for (int i = 0; i < 20 && !gotRHaz; ++i) { if (h.dut.dmaAxi_r_valid) gotRHaz = true; h.step(); }
  assert(gotRHaz);

  // 5d. WRAP Burst (4 beats x 16B starting at offset 0x20 -> beats at 0x20, 0x30, 0x00, 0x10)
  h.send_ar(4, 0x80004120ULL, 3, 4, 2, 0xF); // burst=2 (WRAP), len=3 (4 beats), size=4 (16B)
  for (int i = 0; i < 20 && h.capturedReqs.empty(); ++i) h.step();
  assert(h.capturedReqs.size() == 1 && h.capturedReqs.front().opcode == 0x03 && h.capturedReqs.front().addr == 0x80004100ULL);
  ReqFields rWrap = h.capturedReqs.front(); h.capturedReqs.pop_front();
  DatFields dw0{}, dw1{};
  dw0.tgtId = 8; dw0.srcId = 2; dw0.txnId = rWrap.txnId; dw0.opcode = 0x4; dw0.resp = 2; dw0.dataId = 0;
  dw0.data = {0x0000ULL, 0x0001ULL, 0x0010ULL, 0x0011ULL};
  dw1.tgtId = 8; dw1.srcId = 2; dw1.txnId = rWrap.txnId; dw1.opcode = 0x4; dw1.resp = 2; dw1.dataId = 2;
  dw1.data = {0x0020ULL, 0x0021ULL, 0x0030ULL, 0x0031ULL};
  h.sendDatQ.push_back(dw0); h.sendDatQ.push_back(dw1);
  std::vector<uint64_t> wrapW0;
  for (int i = 0; i < 30 && wrapW0.size() < 4; ++i) {
    if (h.dut.dmaAxi_r_valid) {
      wrapW0.push_back(uint64_t(h.dut.dmaAxi_r_bits_data[0]) | (uint64_t(h.dut.dmaAxi_r_bits_data[1]) << 32));
    }
    h.step();
  }
  assert(wrapW0.size() == 4 && wrapW0[0] == 0x0020ULL && wrapW0[1] == 0x0030ULL && wrapW0[2] == 0x0000ULL && wrapW0[3] == 0x0010ULL);

  // 6. Protocol Retry (RetryAck + PCrdGrant -> re-issue with allowRetry=0, pCrdType=3)
  h.send_ar(6, 0x80005000ULL, 0, 4, 1, 0xF);
  for (int i = 0; i < 20 && h.capturedReqs.empty(); ++i) h.step();
  ReqFields rr0 = h.capturedReqs.front(); h.capturedReqs.pop_front();
  assert(rr0.opcode == 0x03 && rr0.allowRetry == true && rr0.pCrdType == 0);
  RspFields retryAck{}; retryAck.tgtId = 8; retryAck.srcId = 2; retryAck.txnId = rr0.txnId; retryAck.opcode = 0x03; retryAck.pCrdType = 3;
  RspFields pcrdGrant{}; pcrdGrant.tgtId = 8; pcrdGrant.srcId = 2; pcrdGrant.opcode = 0x07; pcrdGrant.pCrdType = 3;
  h.sendRspQ.push_back(retryAck);
  h.sendRspQ.push_back(pcrdGrant);
  for (int i = 0; i < 25 && h.capturedReqs.empty(); ++i) h.step();
  assert(h.capturedReqs.size() == 1);
  ReqFields rr1 = h.capturedReqs.front(); h.capturedReqs.pop_front();
  assert(rr1.opcode == 0x03 && rr1.allowRetry == false && rr1.pCrdType == 3 && rr1.txnId == rr0.txnId);
  DatFields rd0{}, rd1{};
  rd0.tgtId = 8; rd0.srcId = 2; rd0.txnId = rr1.txnId; rd0.opcode = 0x4; rd0.resp = 2; rd0.dataId = 0; rd0.data = {0x7777ULL, 0x8888ULL, 0, 0};
  rd1.tgtId = 8; rd1.srcId = 2; rd1.txnId = rr1.txnId; rd1.opcode = 0x4; rd1.resp = 2; rd1.dataId = 2;
  h.sendDatQ.push_back(rd0); h.sendDatQ.push_back(rd1);
  bool gotRetryR = false;
  for (int i = 0; i < 20 && !gotRetryR; ++i) {
    if (h.dut.dmaAxi_r_valid) { assert(h.dut.dmaAxi_r_bits_id == 6 && h.dut.dmaAxi_r_bits_last); gotRetryR = true; }
    h.step();
  }
  assert(gotRetryR);

  // 7. 4-Outstanding Cross-ID OOO + Strict Same-ID Ordering + PMA Fault (SLVERR)
  // Issue 4 concurrent reads: ID=1 (addr 0x80006000), ID=2 (0x80006040), ID=1 (0x80006080), ID=3 (0x800060C0)
  h.send_ar(1, 0x80006000ULL, 0, 4, 1, 0xF);
  h.send_ar(2, 0x80006040ULL, 0, 4, 1, 0xF);
  h.send_ar(1, 0x80006080ULL, 0, 4, 1, 0xF);
  h.send_ar(3, 0x800060C0ULL, 0, 4, 1, 0xF);
  for (int i = 0; i < 30 && h.capturedReqs.size() < 4; ++i) h.step();
  assert(h.capturedReqs.size() == 4);
  std::vector<ReqFields> q4(h.capturedReqs.begin(), h.capturedReqs.end());
  h.capturedReqs.clear();
  // Complete in order: req[3] (ID=3), req[2] (younger ID=1 — MUST WAIT for req[0]!), req[1] (ID=2), req[0] (older ID=1)
  auto push_read_data = [&](uint16_t tid, uint64_t tag) {
    DatFields a{}, b{};
    a.tgtId = 8; a.srcId = 2; a.txnId = tid; a.opcode = 0x4; a.resp = 2; a.dataId = 0; a.data = {tag, tag + 1, 0, 0};
    b.tgtId = 8; b.srcId = 2; b.txnId = tid; b.opcode = 0x4; b.resp = 2; b.dataId = 2;
    h.sendDatQ.push_back(a); h.sendDatQ.push_back(b);
  };
  push_read_data(q4[3].txnId, 0x3000);
  push_read_data(q4[2].txnId, 0x1002); // younger ID=1 arrives BEFORE older ID=1
  push_read_data(q4[1].txnId, 0x2000);
  std::vector<std::pair<uint8_t, uint64_t>> rOrder;
  for (int i = 0; i < 25; ++i) {
    if (h.dut.dmaAxi_r_valid) {
      uint64_t w0 = uint64_t(h.dut.dmaAxi_r_bits_data[0]) | (uint64_t(h.dut.dmaAxi_r_bits_data[1]) << 32);
      rOrder.push_back({uint8_t(h.dut.dmaAxi_r_bits_id), w0});
    }
    h.step();
  }
  // ID=3 and ID=2 MUST have completed OOO, while younger ID=1 MUST NOT have bypassed older ID=1!
  assert(rOrder.size() == 2);
  assert(rOrder[0].first == 3 && rOrder[0].second == 0x3000);
  assert(rOrder[1].first == 2 && rOrder[1].second == 0x2000);
  // Now complete older ID=1 -> older ID=1 completes BEFORE younger ID=1!
  push_read_data(q4[0].txnId, 0x1001);
  for (int i = 0; i < 25 && rOrder.size() < 4; ++i) {
    if (h.dut.dmaAxi_r_valid) {
      uint64_t w0 = uint64_t(h.dut.dmaAxi_r_bits_data[0]) | (uint64_t(h.dut.dmaAxi_r_bits_data[1]) << 32);
      rOrder.push_back({uint8_t(h.dut.dmaAxi_r_bits_id), w0});
    }
    h.step();
  }
  assert(rOrder.size() == 4);
  assert(rOrder[2].first == 1 && rOrder[2].second == 0x1001);
  assert(rOrder[3].first == 1 && rOrder[3].second == 0x1002);

  // 8. PMA Fault on unmapped address -> SLVERR (2) with zero CHI REQ
  h.send_ar(7, 0x00001000ULL, 0, 4, 1, 0xF);
  bool gotPmaErr = false;
  for (int i = 0; i < 15 && !gotPmaErr; ++i) {
    if (h.dut.dmaAxi_r_valid) {
      assert(h.dut.dmaAxi_r_bits_id == 7 && h.dut.dmaAxi_r_bits_resp == 2 && h.dut.dmaAxi_r_bits_last);
      gotPmaErr = true;
    }
    h.step();
  }
  assert(gotPmaErr && h.capturedReqs.empty());

  // 9. Clean Link Deactivation (STOP)
  h.dut.txEnable = 0;
  for (int i = 0; i < 30; ++i) h.step(false);
  assert(!h.dut.chi_txLinkActiveReq && !h.dut.chi_txLinkActiveAck && !h.dut.chi_rxLinkActiveAck);
  assert(h.peerTxReqCred == 0 && h.peerTxRspCred == 0 && h.peerTxDatCred == 0);
  assert(h.peerRxRspCred == 0 && h.peerRxDatCred == 0);

  std::printf("PASS_RNI_VERILATOR cycles=%llu\n", (unsigned long long)h.cyc);
  return 0;
}
"""
)

SNF_SIM_CPP = (
    '#include "VDitDahA1ChiSnfAxiBridge.h"\n'
    + CHI_CODEC_CPP
    + r"""
struct SnfHarness {
  VDitDahA1ChiSnfAxiBridge dut;
  uint64_t cyc = 0;
  int peerRxReqCred = 0, peerRxDatCred = 0;
  int peerTxRspCred = 0, peerTxDatCred = 0;
  bool prevTxRspPend = false, prevTxDatPend = false;

  std::deque<ReqFields> sendReqQ;
  std::deque<DatFields> sendDatQ;
  std::deque<RspFields> capturedRsps;
  std::deque<DatFields> capturedDats;

  // Byte-addressable backing RAM + AXI4 slave tracking
  std::map<uint64_t, uint8_t> mem;
  struct PendingAr { uint8_t id; uint64_t addr; uint8_t len; uint8_t size; int delay; uint8_t beat; uint8_t resp; };
  struct PendingAw { uint8_t id; uint64_t addr; uint8_t len; uint8_t size; uint8_t beat; uint8_t resp; };
  struct PendingB  { uint8_t id; uint8_t resp; int delay; };
  std::vector<PendingAr> activeArs;
  std::deque<PendingAw> activeAws;
  std::vector<PendingB> activeBs;
  std::vector<std::tuple<uint64_t, uint8_t, uint8_t>> observedAws; // (addr, len, size)
  bool holdReads = false;
  uint8_t nextRResp = 0;
  uint8_t nextBResp = 0;

  void write_mem64(uint64_t addr, uint64_t val) {
    for (int i = 0; i < 8; ++i) mem[addr + i] = uint8_t((val >> (i * 8)) & 0xFF);
  }
  uint64_t read_mem64(uint64_t addr) {
    uint64_t v = 0;
    for (int i = 0; i < 8; ++i) v |= (uint64_t(mem[addr + i]) << (i * 8));
    return v;
  }

  void reset() {
    std::memset(&dut.chi_txReq_flit, 0, sizeof(dut.chi_txReq_flit));
    std::memset(&dut.chi_txRsp_flit, 0, sizeof(dut.chi_txRsp_flit));
    std::memset(&dut.chi_txDat_flit, 0, sizeof(dut.chi_txDat_flit));
    std::memset(&dut.axi_r_bits_data, 0, sizeof(dut.axi_r_bits_data));
    dut.reset_reset = 1;
    dut.txEnable = 0;
    dut.chi_txSActive = 0;
    dut.chi_txLinkActiveReq = 0;
    dut.chi_rxLinkActiveAck = 0;
    dut.chi_txReq_flitPend = 0; dut.chi_txReq_flitV = 0;
    dut.chi_txRsp_flitPend = 0; dut.chi_txRsp_flitV = 0;
    dut.chi_txDat_flitPend = 0; dut.chi_txDat_flitV = 0;
    dut.chi_rxRsp_lcrdv = 0;
    dut.chi_rxDat_lcrdv = 0;
    dut.axi_aw_ready = 1;
    dut.axi_w_ready = 1;
    dut.axi_b_valid = 0;
    dut.axi_ar_ready = 1;
    dut.axi_r_valid = 0;
    for (int i = 0; i < 4; ++i) tick_raw();
    dut.reset_reset = 0;
  }

  void tick_raw() {
    dut.clock_clock = 0; dut.eval();
    dut.clock_clock = 1; dut.eval();
    ++cyc;
  }

  void step(bool link_up = true) {
    // Check strict FLITPEND-before-FLITV on SN-F TX channels (chi.rxRsp & chi.rxDat)
    if (dut.chi_rxRsp_flitV) assert(prevTxRspPend && "SN-F txRsp FLITV without prior FLITPEND");
    if (dut.chi_rxDat_flitV) assert(prevTxDatPend && "SN-F txDat FLITV without prior FLITPEND");

    // Capture outgoing SN-F flits
    if (dut.chi_rxRsp_flitV) {
      assert(peerTxRspCred > 0);
      peerTxRspCred--;
      RspFields r = unpack_rsp(dut.chi_rxRsp_flit.m_storage);
      if (r.opcode != 0) capturedRsps.push_back(r);
    }
    if (dut.chi_rxDat_flitV) {
      assert(peerTxDatCred > 0);
      peerTxDatCred--;
      DatFields d = unpack_dat(dut.chi_rxDat_flit.m_storage);
      if (d.opcode != 0) capturedDats.push_back(d);
    }

    // Track RX L-Credits granted by SN-F
    if (dut.chi_txReq_lcrdv) peerRxReqCred++;
    if (dut.chi_txDat_lcrdv) peerRxDatCred++;

    prevTxRspPend = dut.chi_rxRsp_flitPend;
    prevTxDatPend = dut.chi_rxDat_flitPend;

    // AXI4 Slave Memory acceptance
    if (dut.axi_ar_valid && dut.axi_ar_ready) {
      activeArs.push_back({uint8_t(dut.axi_ar_bits_id), uint64_t(dut.axi_ar_bits_addr),
                           uint8_t(dut.axi_ar_bits_len), uint8_t(dut.axi_ar_bits_size), 1, 0, nextRResp});
      nextRResp = 0;
    }
    if (dut.axi_aw_valid && dut.axi_aw_ready) {
      activeAws.push_back({uint8_t(dut.axi_aw_bits_id), uint64_t(dut.axi_aw_bits_addr),
                           uint8_t(dut.axi_aw_bits_len), uint8_t(dut.axi_aw_bits_size), 0, nextBResp});
      observedAws.push_back({uint64_t(dut.axi_aw_bits_addr), uint8_t(dut.axi_aw_bits_len), uint8_t(dut.axi_aw_bits_size)});
      nextBResp = 0;
    }
    if (dut.axi_w_valid && dut.axi_w_ready) {
      assert(!activeAws.empty() && "AXI W beat without matching AW!");
      auto& aw = activeAws.front();
      uint64_t beatBase = (aw.addr & ~15ULL) + uint64_t(aw.beat) * 16ULL;
      uint16_t strb = uint16_t(dut.axi_w_bits_strb);
      for (int b = 0; b < 16; ++b) {
        if ((strb >> b) & 1u) {
          uint32_t word = dut.axi_w_bits_data[b / 4];
          mem[beatBase + b] = uint8_t((word >> ((b % 4) * 8)) & 0xFF);
        }
      }
      if (dut.axi_w_bits_last) {
        assert(aw.beat == aw.len && "AXI WLAST beat count mismatch!");
        activeBs.push_back({aw.id, aw.resp, 1});
        activeAws.pop_front();
      } else {
        aw.beat++;
      }
    }

    // Drive AXI4 R (out-of-order: serve newest AR first when multiple ready!)
    dut.axi_r_valid = 0;
    if (!holdReads) {
      for (int i = int(activeArs.size()) - 1; i >= 0; --i) {
        if (activeArs[i].delay > 0) { activeArs[i].delay--; continue; }
        auto& ar = activeArs[i];
        uint64_t beatBase = (ar.addr & ~15ULL) + uint64_t(ar.beat) * 16ULL;
        uint64_t w0 = read_mem64(beatBase);
        uint64_t w1 = read_mem64(beatBase + 8);
        dut.axi_r_valid = 1;
        dut.axi_r_bits_id = ar.id;
        dut.axi_r_bits_data[0] = uint32_t(w0);
        dut.axi_r_bits_data[1] = uint32_t(w0 >> 32);
        dut.axi_r_bits_data[2] = uint32_t(w1);
        dut.axi_r_bits_data[3] = uint32_t(w1 >> 32);
        dut.axi_r_bits_resp = ar.resp;
        dut.axi_r_bits_last = (ar.beat == ar.len) ? 1 : 0;
        if (ar.beat == ar.len) activeArs.erase(activeArs.begin() + i);
        else ar.beat++;
        break;
      }
    }

    // Drive AXI4 B
    dut.axi_b_valid = 0;
    for (size_t i = 0; i < activeBs.size(); ++i) {
      if (activeBs[i].delay > 0) { activeBs[i].delay--; continue; }
      dut.axi_b_valid = 1;
      dut.axi_b_bits_id = activeBs[i].id;
      dut.axi_b_bits_resp = activeBs[i].resp;
      activeBs.erase(activeBs.begin() + i);
      break;
    }

    // Peer CHI link handshake
    if (dut.chi_rxLinkActiveReq) {
      dut.chi_rxLinkActiveAck = 1;
    } else if (peerTxRspCred == 0 && peerTxDatCred == 0) {
      dut.chi_rxLinkActiveAck = 0;
    }
    dut.chi_txLinkActiveReq = link_up ? 1 : 0;
    dut.chi_txSActive = link_up ? 1 : 0;

    bool txRun = dut.chi_rxLinkActiveReq && dut.chi_rxLinkActiveAck;
    dut.chi_rxRsp_lcrdv = (txRun && peerTxRspCred < 4) ? 1 : 0;
    dut.chi_rxDat_lcrdv = (txRun && peerTxDatCred < 4) ? 1 : 0;
    if (dut.chi_rxRsp_lcrdv) peerTxRspCred++;
    if (dut.chi_rxDat_lcrdv) peerTxDatCred++;

    // Drive queued REQ / DAT flits into SN-F
    if (!sendReqQ.empty() && peerRxReqCred > 0 && dut.chi_txLinkActiveAck) {
      dut.chi_txReq_flitPend = 1;
      dut.chi_txReq_flitV = 1;
      pack_req(dut.chi_txReq_flit.m_storage, sendReqQ.front());
      sendReqQ.pop_front();
      peerRxReqCred--;
    } else if (!link_up && peerRxReqCred > 0) {
      dut.chi_txReq_flitPend = 1;
      dut.chi_txReq_flitV = 1;
      std::memset(dut.chi_txReq_flit.m_storage, 0, 5 * sizeof(uint32_t));
      peerRxReqCred--;
    } else {
      dut.chi_txReq_flitPend = !sendReqQ.empty() ? 1 : 0;
      dut.chi_txReq_flitV = 0;
    }

    if (!sendDatQ.empty() && peerRxDatCred > 0 && dut.chi_txLinkActiveAck) {
      dut.chi_txDat_flitPend = 1;
      dut.chi_txDat_flitV = 1;
      pack_dat(dut.chi_txDat_flit.m_storage, sendDatQ.front());
      sendDatQ.pop_front();
      peerRxDatCred--;
    } else if (!link_up && peerRxDatCred > 0) {
      dut.chi_txDat_flitPend = 1;
      dut.chi_txDat_flitV = 1;
      std::memset(dut.chi_txDat_flit.m_storage, 0, 12 * sizeof(uint32_t));
      peerRxDatCred--;
    } else {
      dut.chi_txDat_flitPend = !sendDatQ.empty() ? 1 : 0;
      dut.chi_txDat_flitV = 0;
    }

    tick_raw();
  }

  void activate() {
    dut.txEnable = 1;
    for (int i = 0; i < 12; ++i) step(true);
    assert(dut.chi_rxLinkActiveReq && dut.chi_rxLinkActiveAck && dut.chi_txLinkActiveAck);
    assert(peerRxReqCred >= 4 && peerRxDatCred >= 4 && peerTxRspCred >= 4 && peerTxDatCred >= 4);
  }
};

int main() {
  SnfHarness h;
  h.reset();
  h.activate();

  // Preload 64B line at 0x8000_0000
  for (int w = 0; w < 8; ++w) h.write_mem64(0x80000000ULL + w * 8, 0xD000000000000000ULL | uint64_t(w + 1));

  // 1. True DMT cacheable ReadNoSnp (0x04) with Order=NoOrder(0), MemAttr=0x5 -> CompData(CompUC=2):
  //    HN-F(srcId=2, txnId=0x045) asks SN-F to deliver CompData DIRECTLY to RN-F(returnNid=5, returnTxnId=0x321)
  ReqFields rd{};
  rd.tgtId = 16; rd.srcId = 2; rd.txnId = 0x045; rd.returnNid = 5; rd.returnTxnId = 0x321;
  rd.opcode = 0x04; rd.size = 6; rd.addr = 0x80000000ULL; rd.order = 0; rd.memAttr = 0x5; rd.qos = 4;
  h.sendReqQ.push_back(rd);
  for (int i = 0; i < 40 && h.capturedDats.size() < 2; ++i) h.step();
  assert(h.capturedDats.size() == 2);
  DatFields cd0 = h.capturedDats[0], cd1 = h.capturedDats[1];
  h.capturedDats.clear();
  // Verify True DMT fields!
  assert(cd0.opcode == 0x4 && cd0.tgtId == 5 && cd0.txnId == 0x321 && cd0.homeNid == 2 && cd0.dbid == 0x045);
  assert(cd0.srcId == 16 && cd0.resp == 2 && cd0.respErr == 0 && cd0.be == 0 && cd0.dataId == 0);
  assert(cd1.opcode == 0x4 && cd1.tgtId == 5 && cd1.txnId == 0x321 && cd1.homeNid == 2 && cd1.dbid == 0x045);
  assert(cd1.srcId == 16 && cd1.resp == 2 && cd1.respErr == 0 && cd1.be == 0 && cd1.dataId == 2);
  for (int w = 0; w < 4; ++w) assert(cd0.data[w] == (0xD000000000000000ULL | uint64_t(w + 1)));
  for (int w = 0; w < 4; ++w) assert(cd1.data[w] == (0xD000000000000000ULL | uint64_t(w + 5)));

  // 1a. Ordered DMT ReadNoSnp (Order=RequestAccepted(1)) -> ReadReceipt + CompData(CompUC=2) per ARM IHI 0050E.b §4.7.1
  ReqFields rdOrd{};
  rdOrd.tgtId = 16; rdOrd.srcId = 2; rdOrd.txnId = 0x044; rdOrd.returnNid = 5; rdOrd.returnTxnId = 0x320;
  rdOrd.opcode = 0x04; rdOrd.size = 6; rdOrd.addr = 0x80000000ULL; rdOrd.order = 1; rdOrd.memAttr = 0x5; rdOrd.qos = 4;
  h.sendReqQ.push_back(rdOrd);
  for (int i = 0; i < 40 && (h.capturedDats.size() < 2 || h.capturedRsps.empty()); ++i) h.step();
  assert(h.capturedRsps.size() == 1 && "Expected ReadReceipt on ordered ReadNoSnp");
  RspFields rr = h.capturedRsps.front(); h.capturedRsps.pop_front();
  assert(rr.opcode == 0x08 && rr.tgtId == 2 && rr.srcId == 16 && rr.txnId == 0x044 && rr.dbid == 0);
  assert(h.capturedDats.size() == 2);
  assert(h.capturedDats[0].opcode == 0x4 && h.capturedDats[0].resp == 2 && h.capturedDats[0].tgtId == 5 && h.capturedDats[0].txnId == 0x320);
  assert(h.capturedDats[1].opcode == 0x4 && h.capturedDats[1].resp == 2 && h.capturedDats[1].tgtId == 5 && h.capturedDats[1].txnId == 0x320);
  h.capturedDats.clear();

  // 1b. Non-DMT ReadNoSnp (ReturnNID == SrcID == 2, arbitrary ReturnTxnID=0x7FF):
  //     MUST route back to SrcID=2 with TxnID=req.txnId (0x046), DBID=0, and Resp=CompI(0)!
  ReqFields rdNd{};
  rdNd.tgtId = 16; rdNd.srcId = 2; rdNd.txnId = 0x046; rdNd.returnNid = 2; rdNd.returnTxnId = 0x7FF;
  rdNd.opcode = 0x04; rdNd.size = 6; rdNd.addr = 0x80000000ULL; rdNd.order = 0; rdNd.memAttr = 0x5;
  h.sendReqQ.push_back(rdNd);
  for (int i = 0; i < 40 && h.capturedDats.size() < 2; ++i) h.step();
  assert(h.capturedDats.size() == 2);
  assert(h.capturedDats[0].opcode == 0x4 && h.capturedDats[0].resp == 0 && h.capturedDats[0].tgtId == 2 && h.capturedDats[0].txnId == 0x046 && h.capturedDats[0].homeNid == 2 && h.capturedDats[0].dbid == 0);
  assert(h.capturedDats[1].opcode == 0x4 && h.capturedDats[1].resp == 0 && h.capturedDats[1].tgtId == 2 && h.capturedDats[1].txnId == 0x046 && h.capturedDats[1].homeNid == 2 && h.capturedDats[1].dbid == 0);
  h.capturedDats.clear();

  // 1c. ReadNoSnpSep (0x11) MUST emit DataSepResp (0x0b) with Resp=CompI(0)!
  ReqFields rdSep{};
  rdSep.tgtId = 16; rdSep.srcId = 2; rdSep.txnId = 0x047; rdSep.returnNid = 5; rdSep.returnTxnId = 0x322;
  rdSep.opcode = 0x11; rdSep.size = 6; rdSep.addr = 0x80000000ULL; rdSep.order = 0; rdSep.memAttr = 0x5;
  h.sendReqQ.push_back(rdSep);
  for (int i = 0; i < 40 && h.capturedDats.size() < 2; ++i) h.step();
  assert(h.capturedDats.size() == 2);
  assert(h.capturedDats[0].opcode == 0xB && h.capturedDats[0].resp == 0 && h.capturedDats[0].tgtId == 5 && h.capturedDats[0].txnId == 0x322 && h.capturedDats[0].homeNid == 2 && h.capturedDats[0].dbid == 0x047);
  assert(h.capturedDats[1].opcode == 0xB && h.capturedDats[1].resp == 0 && h.capturedDats[1].dataId == 2);
  h.capturedDats.clear();

  // 1d. PrefetchTgt (0x3a) MUST be silently dropped (0 RSP, 0 DAT, 0 AXI AR/AW, credit returned)!
  int credBeforePf = h.peerRxReqCred;
  ReqFields pf{};
  pf.tgtId = 16; pf.srcId = 2; pf.txnId = 0x048; pf.opcode = 0x3A; pf.size = 6; pf.addr = 0x80000000ULL;
  h.sendReqQ.push_back(pf);
  for (int i = 0; i < 15; ++i) h.step();
  assert(h.capturedRsps.empty() && h.capturedDats.empty() && h.activeArs.empty() && h.peerRxReqCred == credBeforePf);

  // 2. Split DBIDResp (0x06) + Comp (0x04) Full 64B Write (WriteNoSnpFull 0x1D)
  h.observedAws.clear();
  ReqFields wf{};
  wf.tgtId = 16; wf.srcId = 2; wf.txnId = 0x088; wf.opcode = 0x1D; wf.size = 6; wf.addr = 0x80000040ULL; wf.memAttr = 0x5;
  h.sendReqQ.push_back(wf);
  for (int i = 0; i < 20 && h.capturedRsps.empty(); ++i) h.step();
  assert(h.capturedRsps.size() == 1);
  RspFields db1 = h.capturedRsps.front(); h.capturedRsps.pop_front();
  assert(db1.opcode == 0x06 && db1.tgtId == 2 && db1.srcId == 16 && db1.txnId == 0x088);
  DatFields wd0{}, wd1{};
  wd0.tgtId = 16; wd0.srcId = 2; wd0.txnId = db1.dbid; wd0.opcode = 0x3; wd0.dataId = 0; wd0.be = 0xFFFFFFFFu;
  wd0.data = {0x101ULL, 0x102ULL, 0x103ULL, 0x104ULL};
  wd1.tgtId = 16; wd1.srcId = 2; wd1.txnId = db1.dbid; wd1.opcode = 0x3; wd1.dataId = 2; wd1.be = 0xFFFFFFFFu;
  wd1.data = {0x105ULL, 0x106ULL, 0x107ULL, 0x108ULL};
  h.sendDatQ.push_back(wd0); h.sendDatQ.push_back(wd1);
  for (int i = 0; i < 40 && h.capturedRsps.empty(); ++i) h.step();
  assert(h.capturedRsps.size() == 1);
  RspFields cp1 = h.capturedRsps.front(); h.capturedRsps.pop_front();
  assert(cp1.opcode == 0x04 && cp1.tgtId == 2 && cp1.txnId == 0x088 && cp1.dbid == db1.dbid && cp1.respErr == 0);
  assert(h.observedAws.size() == 1 && std::get<0>(h.observedAws[0]) == 0x80000040ULL && std::get<1>(h.observedAws[0]) == 3);
  for (int w = 0; w < 8; ++w) assert(h.read_mem64(0x80000040ULL + w * 8) == uint64_t(0x101 + w));

  // 3. Partial-Strobe Contiguous Run Splitting (WriteNoSnpPtl 0x1C):
  //    Discontiguous beats 0 and 3 (hole at beats 1 and 2!) -> MUST split into TWO 1-beat AXI bursts!
  for (int w = 0; w < 8; ++w) h.write_mem64(0x80000080ULL + w * 8, 0xAAAAAAAAAAAAAAAAULL);
  h.observedAws.clear();
  ReqFields wp{};
  wp.tgtId = 16; wp.srcId = 2; wp.txnId = 0x099; wp.opcode = 0x1C; wp.size = 6; wp.addr = 0x80000080ULL; wp.memAttr = 0x5;
  h.sendReqQ.push_back(wp);
  for (int i = 0; i < 20 && h.capturedRsps.empty(); ++i) h.step();
  RspFields db2 = h.capturedRsps.front(); h.capturedRsps.pop_front();
  assert(db2.opcode == 0x06);
  DatFields p0{}, p1{};
  p0.tgtId = 16; p0.srcId = 2; p0.txnId = db2.dbid; p0.opcode = 0x3; p0.dataId = 0; p0.be = 0x000000FFu; // beat 0 low 8B only
  p0.data = {0x1111222233334444ULL, 0, 0, 0};
  p1.tgtId = 16; p1.srcId = 2; p1.txnId = db2.dbid; p1.opcode = 0x3; p1.dataId = 2; p1.be = 0xFF000000u; // beat 3 high 8B only
  p1.data = {0, 0, 0, 0x5555666677778888ULL};
  h.sendDatQ.push_back(p0); h.sendDatQ.push_back(p1);
  for (int i = 0; i < 50 && h.capturedRsps.empty(); ++i) h.step();
  assert(h.capturedRsps.size() == 1 && h.capturedRsps.front().opcode == 0x04 && h.capturedRsps.front().dbid == db2.dbid && h.capturedRsps.front().respErr == 0);
  h.capturedRsps.pop_front();
  assert(h.observedAws.size() == 2 && "Discontiguous partial write must split into 2 AXI AW bursts!");
  assert(std::get<0>(h.observedAws[0]) == 0x80000080ULL && std::get<1>(h.observedAws[0]) == 0);
  assert(std::get<0>(h.observedAws[1]) == 0x800000B0ULL && std::get<1>(h.observedAws[1]) == 0);
  assert(h.read_mem64(0x80000080ULL) == 0x1111222233334444ULL);
  assert(h.read_mem64(0x80000088ULL) == 0xAAAAAAAAAAAAAAAAULL);
  assert(h.read_mem64(0x80000090ULL) == 0xAAAAAAAAAAAAAAAAULL);
  assert(h.read_mem64(0x800000A0ULL) == 0xAAAAAAAAAAAAAAAAULL);
  assert(h.read_mem64(0x800000B8ULL) == 0x5555666677778888ULL);

  // 3b. Partial Write Contiguous Middle Beats (beats 1..2 -> 1 single 2-beat AXI AW!) & All-Zero BE (-> 0 AXI writes!)
  for (int w = 0; w < 8; ++w) h.write_mem64(0x80000100ULL + w * 8, 0xBBBBBBBBBBBBBBBBULL);
  h.observedAws.clear();
  ReqFields wmid{}; wmid.tgtId = 16; wmid.srcId = 2; wmid.txnId = 0x09A; wmid.opcode = 0x1C; wmid.size = 6; wmid.addr = 0x80000100ULL; wmid.memAttr = 0x5;
  h.sendReqQ.push_back(wmid);
  for (int i = 0; i < 20 && h.capturedRsps.empty(); ++i) h.step();
  RspFields dbm = h.capturedRsps.front(); h.capturedRsps.pop_front();
  DatFields pm0{}, pm1{};
  pm0.tgtId = 16; pm0.srcId = 2; pm0.txnId = dbm.dbid; pm0.opcode = 0x3; pm0.dataId = 0; pm0.be = 0xFFFF0000u; // beat 1
  pm0.data = {0, 0, 0x22220001ULL, 0x22220002ULL};
  pm1.tgtId = 16; pm1.srcId = 2; pm1.txnId = dbm.dbid; pm1.opcode = 0x3; pm1.dataId = 2; pm1.be = 0x0000FFFFu; // beat 2
  pm1.data = {0x33330001ULL, 0x33330002ULL, 0, 0};
  h.sendDatQ.push_back(pm0); h.sendDatQ.push_back(pm1);
  for (int i = 0; i < 40 && h.capturedRsps.empty(); ++i) h.step();
  assert(h.capturedRsps.size() == 1 && h.capturedRsps.front().opcode == 0x04 && h.capturedRsps.front().dbid == dbm.dbid);
  h.capturedRsps.pop_front();
  assert(h.observedAws.size() == 1 && std::get<0>(h.observedAws[0]) == 0x80000110ULL && std::get<1>(h.observedAws[0]) == 1);
  assert(h.read_mem64(0x80000100ULL) == 0xBBBBBBBBBBBBBBBBULL && h.read_mem64(0x80000110ULL) == 0x22220001ULL);
  assert(h.read_mem64(0x80000120ULL) == 0x33330001ULL && h.read_mem64(0x80000130ULL) == 0xBBBBBBBBBBBBBBBBULL);

  h.observedAws.clear();
  ReqFields wz{}; wz.tgtId = 16; wz.srcId = 2; wz.txnId = 0x09B; wz.opcode = 0x1C; wz.size = 6; wz.addr = 0x80000140ULL; wz.memAttr = 0x5;
  h.sendReqQ.push_back(wz);
  for (int i = 0; i < 20 && h.capturedRsps.empty(); ++i) h.step();
  RspFields dbz = h.capturedRsps.front(); h.capturedRsps.pop_front();
  DatFields pz0{}, pz1{};
  pz0.tgtId = 16; pz0.srcId = 2; pz0.txnId = dbz.dbid; pz0.opcode = 0x3; pz0.dataId = 0; pz0.be = 0;
  pz1.tgtId = 16; pz1.srcId = 2; pz1.txnId = dbz.dbid; pz1.opcode = 0x3; pz1.dataId = 2; pz1.be = 0;
  h.sendDatQ.push_back(pz0); h.sendDatQ.push_back(pz1);
  for (int i = 0; i < 30 && h.capturedRsps.empty(); ++i) h.step();
  assert(h.capturedRsps.size() == 1 && h.capturedRsps.front().opcode == 0x04 && h.capturedRsps.front().dbid == dbz.dbid && h.capturedRsps.front().respErr == 0);
  h.capturedRsps.pop_front();
  assert(h.observedAws.empty() && "Zero-BE WriteNoSnpPtl must issue zero AXI AW transactions!");

  // 3c. Unaligned single-beat WriteNoSnpPtl (addr=0x80000184, size=3 (8B), BE=0x00FF in container 0x80000180..0x80000187):
  //     SN-F MUST align AWADDR down to 0x80000180 so WSTRB has zero active lanes below AWADDR!
  h.observedAws.clear();
  ReqFields wu{}; wu.tgtId = 16; wu.srcId = 2; wu.txnId = 0x09C; wu.opcode = 0x1C; wu.size = 3; wu.addr = 0x80000184ULL; wu.memAttr = 0x1;
  h.sendReqQ.push_back(wu);
  for (int i = 0; i < 20 && h.capturedRsps.empty(); ++i) h.step();
  RspFields dbu = h.capturedRsps.front(); h.capturedRsps.pop_front();
  DatFields pu{}; pu.tgtId = 16; pu.srcId = 2; pu.txnId = dbu.dbid; pu.opcode = 0x3; pu.dataId = 0; pu.be = 0x000000FFu;
  pu.data = {0xAABBCCDD11223344ULL, 0, 0, 0};
  h.sendDatQ.push_back(pu);
  for (int i = 0; i < 40 && h.capturedRsps.empty(); ++i) h.step();
  assert(h.capturedRsps.size() == 1 && h.capturedRsps.front().opcode == 0x04 && h.capturedRsps.front().dbid == dbu.dbid && h.capturedRsps.front().respErr == 0);
  h.capturedRsps.pop_front();
  assert(h.observedAws.size() == 1 && std::get<0>(h.observedAws[0]) == 0x80000180ULL && std::get<1>(h.observedAws[0]) == 0 && std::get<2>(h.observedAws[0]) == 3);
  assert(h.read_mem64(0x80000180ULL) == 0xAABBCCDD11223344ULL);

  // 3d. Split-response WriteNoSnpPtl (64B) on non-zero slot (dbid != 0) + 2-beat WriteDataCancel (0x07):
  //     Must wait for BOTH beats (did=2 then did=0) before emitting Comp, issue ZERO AXI writes,
  //     and return Comp with dbid preserved (matching DBIDResp.dbid != 0)!
  h.observedAws.clear();
  h.holdReads = true;
  ReqFields rHold{};
  rHold.tgtId = 16; rHold.srcId = 2; rHold.txnId = 0x09D; rHold.returnNid = 2; rHold.returnTxnId = 0x09D;
  rHold.opcode = 0x04; rHold.size = 6; rHold.addr = 0x80000200ULL; rHold.memAttr = 0x5;
  h.sendReqQ.push_back(rHold);
  for (int i = 0; i < 10 && h.activeArs.empty(); ++i) h.step();
  assert(h.activeArs.size() == 1 && "Slot 0 must be held busy by ReadNoSnp");
  ReqFields wCan{};
  wCan.tgtId = 16; wCan.srcId = 2; wCan.txnId = 0x09E; wCan.opcode = 0x1C; wCan.size = 6; wCan.addr = 0x80000240ULL; wCan.memAttr = 0x1;
  h.sendReqQ.push_back(wCan);
  for (int i = 0; i < 20 && h.capturedRsps.empty(); ++i) h.step();
  assert(h.capturedRsps.size() == 1);
  RspFields dbCan = h.capturedRsps.front(); h.capturedRsps.pop_front();
  assert(dbCan.opcode == 0x06 && dbCan.txnId == 0x09E && dbCan.dbid != 0);
  DatFields canDat1{};
  canDat1.tgtId = 16; canDat1.srcId = 2; canDat1.txnId = dbCan.dbid; canDat1.opcode = 0x7; canDat1.dataId = 2; canDat1.be = 0;
  h.sendDatQ.push_back(canDat1);
  for (int i = 0; i < 12; ++i) h.step();
  assert(h.capturedRsps.empty() && "64B WriteDataCancel must NOT emit Comp after only 1 of 2 beats!");
  DatFields canDat0{};
  canDat0.tgtId = 16; canDat0.srcId = 2; canDat0.txnId = dbCan.dbid; canDat0.opcode = 0x7; canDat0.dataId = 0; canDat0.be = 0;
  h.sendDatQ.push_back(canDat0);
  for (int i = 0; i < 30 && h.capturedRsps.empty(); ++i) h.step();
  assert(h.capturedRsps.size() == 1);
  RspFields cpCan = h.capturedRsps.front(); h.capturedRsps.pop_front();
  assert(cpCan.opcode == 0x04 && cpCan.txnId == 0x09E && cpCan.dbid == dbCan.dbid && cpCan.respErr == 0);
  assert(h.observedAws.empty() && "WriteDataCancel must issue zero AXI AW transactions!");

  // 3e. Single-beat (<=32B, size=3) WriteNoSnpPtl cancelled with 1 WriteDataCancel beat completes immediately!
  ReqFields wCan1{};
  wCan1.tgtId = 16; wCan1.srcId = 2; wCan1.txnId = 0x09F; wCan1.opcode = 0x1C; wCan1.size = 3; wCan1.addr = 0x80000280ULL; wCan1.memAttr = 0x1;
  h.sendReqQ.push_back(wCan1);
  for (int i = 0; i < 20 && h.capturedRsps.empty(); ++i) h.step();
  assert(h.capturedRsps.size() == 1);
  RspFields dbCan1 = h.capturedRsps.front(); h.capturedRsps.pop_front();
  assert(dbCan1.opcode == 0x06 && dbCan1.txnId == 0x09F && dbCan1.dbid != 0);
  DatFields canSingle{};
  canSingle.tgtId = 16; canSingle.srcId = 2; canSingle.txnId = dbCan1.dbid; canSingle.opcode = 0x7; canSingle.dataId = 0; canSingle.be = 0;
  h.sendDatQ.push_back(canSingle);
  for (int i = 0; i < 30 && h.capturedRsps.empty(); ++i) h.step();
  assert(h.capturedRsps.size() == 1);
  RspFields cpCan1 = h.capturedRsps.front(); h.capturedRsps.pop_front();
  assert(cpCan1.opcode == 0x04 && cpCan1.txnId == 0x09F && cpCan1.dbid == dbCan1.dbid && cpCan1.respErr == 0);
  assert(h.observedAws.empty() && "Single-beat WriteDataCancel must issue zero AXI AW transactions!");

  h.holdReads = false;
  for (int i = 0; i < 40 && h.capturedDats.size() < 2; ++i) h.step();
  assert(h.capturedDats.size() == 2);
  h.capturedDats.clear();

  // 4. AXI SLVERR/DECERR -> CHI NDERR (3) on both Write Comp and Read CompData
  h.nextBResp = 2; // SLVERR
  ReqFields we{}; we.tgtId = 16; we.srcId = 2; we.txnId = 0x0AA; we.opcode = 0x1D; we.size = 6; we.addr = 0x800000C0ULL; we.memAttr = 0x1;
  h.sendReqQ.push_back(we);
  for (int i = 0; i < 20 && h.capturedRsps.empty(); ++i) h.step();
  RspFields dbe = h.capturedRsps.front(); h.capturedRsps.pop_front();
  wd0.txnId = dbe.dbid; wd1.txnId = dbe.dbid;
  h.sendDatQ.push_back(wd0); h.sendDatQ.push_back(wd1);
  for (int i = 0; i < 40 && h.capturedRsps.empty(); ++i) h.step();
  assert(h.capturedRsps.size() == 1 && h.capturedRsps.front().opcode == 0x04 && h.capturedRsps.front().dbid == dbe.dbid && h.capturedRsps.front().respErr == 3);
  h.capturedRsps.pop_front();

  h.nextRResp = 3; // DECERR
  ReqFields re{}; re.tgtId = 16; re.srcId = 2; re.txnId = 0x0AB; re.returnNid = 6; re.returnTxnId = 0x400;
  re.opcode = 0x04; re.size = 6; re.addr = 0x800000C0ULL; re.memAttr = 0x1;
  h.sendReqQ.push_back(re);
  for (int i = 0; i < 40 && h.capturedDats.size() < 2; ++i) h.step();
  assert(h.capturedDats.size() == 2 && h.capturedDats[0].respErr == 3 && h.capturedDats[1].respErr == 3);
  h.capturedDats.clear();

  // 5. 4-Slot Concurrent Non-Blocking DMT Reads (all 4 AXI ARs issued before any R returns!)
  for (int s = 0; s < 4; ++s) {
    uint64_t base = 0x80001000ULL + s * 64ULL;
    for (int w = 0; w < 8; ++w) h.write_mem64(base + w * 8, (uint64_t(s + 1) << 32) | uint64_t(w));
    ReqFields r{};
    r.tgtId = 16; r.srcId = 2; r.txnId = 0x100 + s; r.returnNid = 10 + s; r.returnTxnId = 0x500 + s;
    r.opcode = 0x04; r.size = 6; r.addr = base; r.memAttr = 0x5;
    h.sendReqQ.push_back(r);
  }
  h.holdReads = true;
  for (int i = 0; i < 20; ++i) h.step();
  assert(h.activeArs.size() == 4 && "All 4 concurrent ReadNoSnp must issue AXI ARs simultaneously!");
  h.holdReads = false;
  for (int i = 0; i < 80 && h.capturedDats.size() < 8; ++i) h.step();
  assert(h.capturedDats.size() == 8);
  // Because AXI slave serves newest AR first, slot 3 (returnNid=13) completes BEFORE slot 0 (returnNid=10)!
  assert(h.capturedDats[0].tgtId == 13 && h.capturedDats[0].txnId == 0x503);
  h.capturedDats.clear();

  // 6. Same-64B-Line RAW Hazard Serialization: Write(0x80002000) immediately followed by Read(0x80002000)
  ReqFields wh{}, rh{};
  wh.tgtId = 16; wh.srcId = 2; wh.txnId = 0x200; wh.opcode = 0x1D; wh.size = 6; wh.addr = 0x80002000ULL; wh.memAttr = 0x5;
  rh.tgtId = 16; rh.srcId = 2; rh.txnId = 0x201; rh.returnNid = 7; rh.returnTxnId = 0x777;
  rh.opcode = 0x04; rh.size = 6; rh.addr = 0x80002000ULL; rh.memAttr = 0x5;
  h.sendReqQ.push_back(wh);
  h.sendReqQ.push_back(rh);
  for (int i = 0; i < 20 && h.capturedRsps.empty(); ++i) h.step();
  RspFields dbh = h.capturedRsps.front(); h.capturedRsps.pop_front();
  assert(dbh.opcode == 0x06 && h.activeArs.empty() && "Read to same line must wait for in-flight Write!");
  DatFields wh0{}, wh1{};
  wh0.tgtId = 16; wh0.srcId = 2; wh0.txnId = dbh.dbid; wh0.opcode = 0x3; wh0.dataId = 0; wh0.be = 0xFFFFFFFFu;
  wh0.data = {0xF00DCAFE11111111ULL, 0xF00DCAFE22222222ULL, 0xF00DCAFE33333333ULL, 0xF00DCAFE44444444ULL};
  wh1.tgtId = 16; wh1.srcId = 2; wh1.txnId = dbh.dbid; wh1.opcode = 0x3; wh1.dataId = 2; wh1.be = 0xFFFFFFFFu;
  wh1.data = {0xF00DCAFE55555555ULL, 0xF00DCAFE66666666ULL, 0xF00DCAFE77777777ULL, 0xF00DCAFE88888888ULL};
  h.sendDatQ.push_back(wh0); h.sendDatQ.push_back(wh1);
  for (int i = 0; i < 80 && (h.capturedRsps.empty() || h.capturedDats.size() < 2); ++i) h.step();
  assert(h.capturedRsps.size() == 1 && h.capturedRsps.front().opcode == 0x04);
  assert(h.capturedDats.size() == 2 && h.capturedDats[0].tgtId == 7 && h.capturedDats[0].txnId == 0x777);
  assert(h.capturedDats[0].data[0] == 0xF00DCAFE11111111ULL && h.capturedDats[1].data[3] == 0xF00DCAFE88888888ULL);

  // 7. Clean Link Deactivation (STOP)
  h.dut.txEnable = 0;
  for (int i = 0; i < 30; ++i) h.step(false);
  assert(!h.dut.chi_rxLinkActiveReq && !h.dut.chi_rxLinkActiveAck && !h.dut.chi_txLinkActiveAck);
  assert(h.peerRxReqCred == 0 && h.peerRxDatCred == 0 && h.peerTxRspCred == 0 && h.peerTxDatCred == 0);

  std::printf("PASS_SNF_VERILATOR cycles=%llu\n", (unsigned long long)h.cyc);
  return 0;
}
"""
)

SNF_EWA_SIM_CPP = (
    '#include "VDitDahA1ChiSnfAxiBridge.h"\n'
    + CHI_CODEC_CPP
    + r"""
int main() {
  VDitDahA1ChiSnfAxiBridge dut;
  auto tick = [&]() { dut.clock_clock = 0; dut.eval(); dut.clock_clock = 1; dut.eval(); };
  std::memset(&dut.chi_txReq_flit, 0, sizeof(dut.chi_txReq_flit));
  std::memset(&dut.chi_txRsp_flit, 0, sizeof(dut.chi_txRsp_flit));
  std::memset(&dut.chi_txDat_flit, 0, sizeof(dut.chi_txDat_flit));
  dut.reset_reset = 1; dut.txEnable = 1; dut.chi_txLinkActiveReq = 1; dut.chi_txSActive = 1;
  dut.axi_aw_ready = 1; dut.axi_w_ready = 1; dut.axi_ar_ready = 1;
  for (int i = 0; i < 4; ++i) tick();
  dut.reset_reset = 0;
  int reqCred = 0, datCred = 0, rspSent = 0;
  bool sentReq = false, sentDat0 = false, sentDat1 = false, sawAw = false, sawCompDbid = false;
  uint16_t gotDbid = 0;
  for (int cyc = 0; cyc < 60; ++cyc) {
    if (dut.chi_rxLinkActiveReq) dut.chi_rxLinkActiveAck = 1;
    dut.chi_rxRsp_lcrdv = (dut.chi_rxLinkActiveReq && dut.chi_rxLinkActiveAck && cyc < 8) ? 1 : 0;
    dut.chi_rxDat_lcrdv = 0;
    if (dut.chi_txReq_lcrdv) reqCred++;
    if (dut.chi_txDat_lcrdv) datCred++;
    if (dut.chi_rxRsp_flitV) {
      RspFields r = unpack_rsp(dut.chi_rxRsp_flit.m_storage);
      if (r.opcode != 0) {
        rspSent++;
        assert(r.opcode == 0x05 && "EWA WriteNoSnpFull must emit CompDBIDResp (0x05)!");
        sawCompDbid = true;
        gotDbid = r.dbid;
      }
    }
    if (dut.axi_aw_valid && dut.axi_aw_ready) sawAw = true;
    dut.axi_b_valid = (dut.axi_w_valid && dut.axi_w_ready && dut.axi_w_bits_last) ? 1 : 0;
    dut.axi_b_bits_id = gotDbid;
    dut.axi_b_bits_resp = 0;

    dut.chi_txReq_flitV = 0; dut.chi_txReq_flitPend = 0;
    if (!sentReq && reqCred > 0 && dut.chi_txLinkActiveAck) {
      ReqFields wf{}; wf.tgtId = 16; wf.srcId = 2; wf.txnId = 0x111; wf.opcode = 0x1D; wf.size = 6; wf.addr = 0x80000000ULL; wf.memAttr = 0x5; // EWA=1
      pack_req(dut.chi_txReq_flit.m_storage, wf);
      dut.chi_txReq_flitPend = 1; dut.chi_txReq_flitV = 1; reqCred--; sentReq = true;
    }
    dut.chi_txDat_flitV = 0; dut.chi_txDat_flitPend = 0;
    if (sawCompDbid && !sentDat0 && datCred > 0) {
      DatFields d{}; d.tgtId = 16; d.srcId = 2; d.txnId = gotDbid; d.opcode = 0x3; d.dataId = 0; d.be = 0xFFFFFFFFu;
      pack_dat(dut.chi_txDat_flit.m_storage, d);
      dut.chi_txDat_flitPend = 1; dut.chi_txDat_flitV = 1; datCred--; sentDat0 = true;
    } else if (sentDat0 && !sentDat1 && datCred > 0) {
      DatFields d{}; d.tgtId = 16; d.srcId = 2; d.txnId = gotDbid; d.opcode = 0x3; d.dataId = 2; d.be = 0xFFFFFFFFu;
      pack_dat(dut.chi_txDat_flit.m_storage, d);
      dut.chi_txDat_flitPend = 1; dut.chi_txDat_flitV = 1; datCred--; sentDat1 = true;
    }
    tick();
  }
  assert(sawCompDbid && sawAw && rspSent == 1 && "CompDBIDResp must be the sole RSP (no duplicate Comp)!");
  std::printf("PASS_SNF_EWA_VERILATOR\n");
  return 0;
}
"""
)


def test_chi_rni_snf_elaborate_and_lint() -> None:
    rni_sv, snf_sv, snf_ewa_sv = _ensure_staged_sv(STAGED_ROOT)

    verilator_lint_rtl(rni_sv, "DitDahA1ChiRniDmaBridge", allow_unused_signal=True)
    verilator_lint_rtl(snf_sv, "DitDahA1ChiSnfAxiBridge", allow_unused_signal=True)
    verilator_lint_rtl(snf_ewa_sv, "DitDahA1ChiSnfAxiBridge", allow_unused_signal=True)

    rni_text = (rni_sv / "DitDahA1ChiRniDmaBridge.sv").read_text()
    assert re.search(r"\[134:0\]\s+chi_txReq_flit", rni_text), "RN-I TX REQ flit must be 135 bits"
    assert re.search(r"\[64:0\]\s+chi_txRsp_flit", rni_text), "RN-I TX RSP flit must be 65 bits"
    assert re.search(r"\[369:0\]\s+chi_txDat_flit", rni_text), "RN-I TX DAT flit must be 370 bits"
    assert "rxSnp" not in rni_text, "RN-I must not instantiate rxSnp (hasSnp = false)"

    snf_text = (snf_sv / "DitDahA1ChiSnfAxiBridge.sv").read_text()
    assert re.search(r"\[134:0\]\s+chi_txReq_flit", snf_text), "SN-F RX REQ flit must be 135 bits"
    assert re.search(r"\[64:0\]\s+chi_rxRsp_flit", snf_text), "SN-F TX RSP flit must be 65 bits"
    assert re.search(r"\[369:0\]\s+chi_rxDat_flit", snf_text), "SN-F TX DAT flit must be 370 bits"
    assert "rxSnp" not in snf_text, "SN-F must not instantiate rxSnp (hasSnp = false)"


def test_chi_rni_snf_sby_formal_and_negative_mutants() -> None:
    res = run_chi_rni_snf_sby(STAGED_ROOT, prove_depth=12, cover_depth=28, max_workers=4)
    assert res["verilatorLint"] == "PASS"
    by_tag = {t["tag"]: t for t in res["tasks"]}
    for tag in ("rni_prove", "snf_split_prove", "snf_ewa_prove"):
        assert by_tag[tag]["status"] == "PASS"
        assert by_tag[tag]["solver_status"] == "PASS"
    for tag in ("rni_cover", "snf_split_cover"):
        assert by_tag[tag]["status"] == "PASS"
        assert by_tag[tag]["solver_status"] == "PASS"
    for tag in ("rni_neg_flit_outside_run", "rni_neg_bad_dbid", "snf_neg_dmt_wrong_tgt", "snf_neg_rsp_outside_run"):
        assert by_tag[tag]["status"] == "CAUGHT"
        assert by_tag[tag]["solver_status"] == "FAIL"


def test_chi_rni_verilator_dma_behavior(tmp_path: Path) -> None:
    rni_sv, _, _ = _ensure_staged_sv(STAGED_ROOT)
    out = _build_and_run_verilator(
        rni_sv / "DitDahA1ChiRniDmaBridge.sv",
        "DitDahA1ChiRniDmaBridge",
        RNI_SIM_CPP,
        tmp_path / "rni_sim",
    )
    assert "PASS_RNI_VERILATOR" in out


def test_chi_snf_verilator_dmt_and_split_writes(tmp_path: Path) -> None:
    _, snf_sv, snf_ewa_sv = _ensure_staged_sv(STAGED_ROOT)
    out = _build_and_run_verilator(
        snf_sv / "DitDahA1ChiSnfAxiBridge.sv",
        "DitDahA1ChiSnfAxiBridge",
        SNF_SIM_CPP,
        tmp_path / "snf_sim",
    )
    assert "PASS_SNF_VERILATOR" in out

    out_ewa = _build_and_run_verilator(
        snf_ewa_sv / "DitDahA1ChiSnfAxiBridge.sv",
        "DitDahA1ChiSnfAxiBridge",
        SNF_EWA_SIM_CPP,
        tmp_path / "snf_ewa_sim",
    )
    assert "PASS_SNF_EWA_VERILATOR" in out_ewa
