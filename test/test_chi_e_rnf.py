#!/usr/bin/env python3
# SPDX-FileCopyrightText: 2026 Huang Rui <vowstar@gmail.com>
# SPDX-License-Identifier: MIT
"""Elaboration, lint, SBY formal, and Verilator cycle-accurate tests for AMBA 5 CHI-E RN-F."""

from __future__ import annotations

import json
import os
from pathlib import Path
import re
import subprocess
import sys

import pytest

REPO_ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(REPO_ROOT / "formal" / "chi_rnf"))
from chi_rnf_sby import elaborate_chi_rnf, run_chi_rnf_sby, verilator_lint_rnf  # noqa: E402


SIM_CPP = r"""// SPDX-FileCopyrightText: 2026 Huang Rui <vowstar@gmail.com>
// SPDX-License-Identifier: MIT
#include <cassert>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <deque>
#include <iostream>
#include <vector>

#include "VDitDahA1ChiRnf.h"
#include "verilated.h"

namespace {

constexpr uint32_t RNF_NODE_ID = 1;
constexpr uint32_t HNF_NODE_ID = 2;
constexpr uint32_t PEER_NODE_ID = 5;
constexpr uint32_t SNF_NODE_ID = 9;

// CHI-E Opcodes
constexpr uint32_t REQ_LCRD_RET    = 0x00;
constexpr uint32_t REQ_READ_SH     = 0x01;
constexpr uint32_t REQ_READ_NOSNP  = 0x04;
constexpr uint32_t REQ_READ_UNIQ   = 0x07;
constexpr uint32_t REQ_CLEAN_UNIQ  = 0x0b;
constexpr uint32_t REQ_WB_FULL     = 0x1b;
constexpr uint32_t REQ_WR_NOSNP_PTL = 0x1c;
constexpr uint32_t REQ_ATOMIC_LD_ADD = 0x30;
constexpr uint32_t REQ_ATOMIC_CMP    = 0x39;

constexpr uint32_t SNP_LCRD_RET    = 0x00;
constexpr uint32_t SNP_UNIQUE      = 0x07;
constexpr uint32_t SNP_MAKE_INV    = 0x0a;
constexpr uint32_t SNP_DVM_OP      = 0x0d;
constexpr uint32_t SNP_QUERY       = 0x10;
constexpr uint32_t SNP_SHARED_FWD  = 0x11;
constexpr uint32_t SNP_ONCE_FWD    = 0x13;
constexpr uint32_t SNP_UNIQUE_FWD  = 0x17;

constexpr uint32_t RSP_LCRD_RET    = 0x00;
constexpr uint32_t RSP_SNP_RESP    = 0x01;
constexpr uint32_t RSP_COMP_ACK    = 0x02;
constexpr uint32_t RSP_RETRY_ACK   = 0x03;
constexpr uint32_t RSP_COMP        = 0x04;
constexpr uint32_t RSP_COMP_DBID   = 0x05;
constexpr uint32_t RSP_DBID        = 0x06;
constexpr uint32_t RSP_PCRD_GRANT  = 0x07;
constexpr uint32_t RSP_SNP_FWDED   = 0x09;
constexpr uint32_t RSP_RESP_SEP    = 0x0b;

constexpr uint32_t DAT_LCRD_RET    = 0x0;
constexpr uint32_t DAT_SNP_RESP    = 0x1;
constexpr uint32_t DAT_CB_WR       = 0x2;
constexpr uint32_t DAT_NCB_WR      = 0x3;
constexpr uint32_t DAT_COMP_DATA   = 0x4;
constexpr uint32_t DAT_SNP_FWDED   = 0x6;
constexpr uint32_t DAT_DATA_SEP    = 0xb;

constexpr uint32_t RESP_I     = 0x0;
constexpr uint32_t RESP_SC    = 0x1;
constexpr uint32_t RESP_UC    = 0x2;
constexpr uint32_t RESP_I_PD  = 0x4;
constexpr uint32_t RESP_UD_PD = 0x6;

// CoherentLink Opcodes
constexpr uint32_t CL_REQ_READ_SH    = 0;
constexpr uint32_t CL_REQ_READ_UNIQ  = 1;
constexpr uint32_t CL_REQ_CLEAN_UNIQ = 2;
constexpr uint32_t CL_REQ_WB_FULL    = 3;
constexpr uint32_t CL_REQ_WR_NOSNP   = 4;
constexpr uint32_t CL_REQ_RD_NOSNP   = 5;
constexpr uint32_t CL_REQ_ATOMIC     = 6;

constexpr uint32_t CL_RSP_COMP       = 0;
constexpr uint32_t CL_RSP_SNPI       = 3;
constexpr uint32_t CL_RSP_SNPS       = 4;
constexpr uint32_t CL_RSP_SNP_DIRTY  = 5;
constexpr uint32_t CL_RSP_WR_RESP    = 6;

constexpr uint32_t CL_DAT_COMP       = 0;
constexpr uint32_t CL_DAT_SNP        = 1;
constexpr uint32_t CL_DAT_CB_WR      = 2;
constexpr uint32_t CL_DAT_NCB_WR     = 3;
constexpr uint32_t CL_DAT_FWD        = 4;

template <size_t N>
uint64_t get_bits(const VlWide<N>& w, int lsb, int width) {
  uint64_t val = 0;
  for (int i = 0; i < width; ++i) {
    int bit = lsb + i;
    if ((w[bit / 32] >> (bit % 32)) & 1U) {
      val |= (uint64_t(1) << i);
    }
  }
  return val;
}

template <size_t N>
void set_bits(VlWide<N>& w, int lsb, int width, uint64_t val) {
  for (int i = 0; i < width; ++i) {
    int bit = lsb + i;
    if ((val >> i) & 1ULL) {
      w[bit / 32] |= (1U << (bit % 32));
    } else {
      w[bit / 32] &= ~(1U << (bit % 32));
    }
  }
}

template <size_t N>
void clear_wide(VlWide<N>& w) {
  for (size_t i = 0; i < N; ++i) w[i] = 0;
}

struct ReqFlit {
  uint32_t tgtId, srcId, txnId, opcode, size, allowRetry, pCrdType, memAttr, snpAttr, expCompAck;
  uint64_t addr;
};

struct RspFlit {
  uint32_t tgtId, srcId, txnId, opcode, respErr, resp, fwdState, dbid, pCrdType;
};

struct DatFlit {
  uint32_t tgtId, srcId, txnId, homeNid, opcode, respErr, resp, dataSource, dbid, ccid, dataId, traceTag;
  uint32_t be;
  uint64_t data[4];
};

ReqFlit unpack_req(const VlWide<5>& w) {
  ReqFlit f{};
  f.tgtId      = uint32_t(get_bits(w, 4, 7));
  f.srcId      = uint32_t(get_bits(w, 11, 7));
  f.txnId      = uint32_t(get_bits(w, 18, 12));
  f.opcode     = uint32_t(get_bits(w, 50, 7));
  f.size       = uint32_t(get_bits(w, 57, 3));
  f.addr       = get_bits(w, 60, 48);
  f.allowRetry = uint32_t(get_bits(w, 110, 1));
  f.pCrdType   = uint32_t(get_bits(w, 113, 4));
  f.memAttr    = uint32_t(get_bits(w, 117, 4));
  f.snpAttr    = uint32_t(get_bits(w, 121, 1));
  f.expCompAck = uint32_t(get_bits(w, 131, 1));
  return f;
}

RspFlit unpack_rsp(const VlWide<3>& w) {
  RspFlit f{};
  f.tgtId    = uint32_t(get_bits(w, 4, 7));
  f.srcId    = uint32_t(get_bits(w, 11, 7));
  f.txnId    = uint32_t(get_bits(w, 18, 12));
  f.opcode   = uint32_t(get_bits(w, 30, 5));
  f.respErr  = uint32_t(get_bits(w, 35, 2));
  f.resp     = uint32_t(get_bits(w, 37, 3));
  f.fwdState = uint32_t(get_bits(w, 40, 3));
  f.dbid     = uint32_t(get_bits(w, 46, 12));
  f.pCrdType = uint32_t(get_bits(w, 58, 4));
  return f;
}

DatFlit unpack_dat(const VlWide<12>& w) {
  DatFlit f{};
  f.tgtId      = uint32_t(get_bits(w, 4, 7));
  f.srcId      = uint32_t(get_bits(w, 11, 7));
  f.txnId      = uint32_t(get_bits(w, 18, 12));
  f.homeNid    = uint32_t(get_bits(w, 30, 7));
  f.opcode     = uint32_t(get_bits(w, 37, 4));
  f.respErr    = uint32_t(get_bits(w, 41, 2));
  f.resp       = uint32_t(get_bits(w, 43, 3));
  f.dataSource = uint32_t(get_bits(w, 46, 4));
  f.dbid       = uint32_t(get_bits(w, 53, 12));
  f.ccid       = uint32_t(get_bits(w, 65, 2));
  f.dataId     = uint32_t(get_bits(w, 67, 2));
  f.traceTag   = uint32_t(get_bits(w, 81, 1));
  f.be         = uint32_t(get_bits(w, 82, 32));
  for (int i = 0; i < 4; ++i) f.data[i] = get_bits(w, 114 + i * 64, 64);
  return f;
}

VlWide<3> pack_snp(uint32_t srcId, uint32_t txnId, uint32_t fwdNid, uint32_t fwdTxnId,
                   uint32_t opcode, uint64_t addr, bool retToSrc) {
  VlWide<3> w;
  clear_wide(w);
  set_bits(w, 4, 7, srcId);
  set_bits(w, 11, 12, txnId);
  set_bits(w, 23, 7, fwdNid);
  set_bits(w, 30, 12, fwdTxnId);
  set_bits(w, 42, 5, opcode);
  set_bits(w, 47, 45, (addr >> 3) & ((1ULL << 45) - 1));
  set_bits(w, 92, 1, 1);
  set_bits(w, 94, 1, retToSrc ? 1 : 0);
  return w;
}

VlWide<3> pack_rsp(uint32_t tgtId, uint32_t srcId, uint32_t txnId, uint32_t opcode,
                   uint32_t resp, uint32_t dbid, uint32_t pCrdType = 0, bool traceTag = false) {
  VlWide<3> w;
  clear_wide(w);
  set_bits(w, 4, 7, tgtId);
  set_bits(w, 11, 7, srcId);
  set_bits(w, 18, 12, txnId);
  set_bits(w, 30, 5, opcode);
  set_bits(w, 37, 3, resp);
  set_bits(w, 46, 12, dbid);
  set_bits(w, 58, 4, pCrdType);
  set_bits(w, 64, 1, traceTag ? 1 : 0);
  return w;
}

VlWide<12> pack_dat(uint32_t tgtId, uint32_t srcId, uint32_t txnId, uint32_t homeNid,
                    uint32_t opcode, uint32_t resp, uint32_t dbid, uint32_t dataId,
                    uint32_t be, const uint64_t data[4]) {
  VlWide<12> w;
  clear_wide(w);
  set_bits(w, 4, 7, tgtId);
  set_bits(w, 11, 7, srcId);
  set_bits(w, 18, 12, txnId);
  set_bits(w, 30, 7, homeNid);
  set_bits(w, 37, 4, opcode);
  set_bits(w, 43, 3, resp);
  set_bits(w, 53, 12, dbid);
  set_bits(w, 67, 2, dataId);
  set_bits(w, 82, 32, be);
  for (int i = 0; i < 4; ++i) set_bits(w, 114 + i * 64, 64, data[i]);
  return w;
}

struct ClDatIn {
  uint32_t txnId, beat, last, dirty, exclusiveOk, fault;
  uint64_t data[4];
};

struct ClRspIn {
  uint32_t opcode, txnId, fault, exclusiveOk;
};

struct ClSnpOut {
  uint32_t opcode;
  uint64_t addr;
  bool retToSrc, invalidate;
};

class Harness {
 public:
  VDitDahA1ChiRnf dut;
  uint64_t cycle = 0;

  // Peer credit pools (peer holds credits granted by RN-F on RX; peer grants credits to RN-F on TX)
  int peerRxSnpCred = 0, peerRxRspCred = 0, peerRxDatCred = 0;
  int peerTxReqLent = 0, peerTxRspLent = 0, peerTxDatLent = 0;
  bool peerDeactivating = false;
  bool peerGrantTxCredits = true;

  std::deque<ReqFlit> txReqs;
  std::deque<RspFlit> txRsps;
  std::deque<DatFlit> txDats;
  int txReqReturns = 0, txRspReturns = 0, txDatReturns = 0;

  std::deque<ClDatIn> clDatIns;
  std::deque<ClRspIn> clRspIns;
  std::deque<ClSnpOut> clSnps;

  // Queues to inject on RX channels
  std::deque<VlWide<3>> rxSnpQ;
  std::deque<VlWide<3>> rxRspQ;
  std::deque<VlWide<12>> rxDatQ;

  // One-shot cluster drives
  bool drvClDatOutValid = false;
  uint32_t drvClDatOutOp = 0, drvClDatOutTxn = 0, drvClDatOutBeat = 0, drvClDatOutDirty = 0;
  uint32_t drvClDatOutMask = 0xffffffffU;
  uint64_t drvClDatOutData[4] = {0, 0, 0, 0};

  bool drvClRspOutValid = false;
  uint32_t drvClRspOutOp = 0, drvClRspOutDirty = 0;

  bool prevTxReqPend = false, prevTxRspPend = false, prevTxDatPend = false;

  Harness() {
    dut.clock_clock = 0;
    dut.reset_reset = 1;
    dut.linkEnable = 0;
    dut.cluster_req_valid = 0;
    dut.cluster_snp_ready = 1;
    dut.cluster_rspOut_valid = 0;
    dut.cluster_rspIn_ready = 1;
    dut.cluster_datOut_valid = 0;
    dut.cluster_datIn_ready = 1;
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
    dut.chi_rxSnp_flitPend = 0;
    dut.chi_rxSnp_flitV = 0;
    dut.eval();
  }

  void tick() {
    // Prepare peer-driven inputs before posedge
    // TX Link activation ack mirrors txLinkActiveReq when running, drops when all credits returned
    if (dut.reset_reset) {
      dut.chi_txLinkActiveAck = 0;
      dut.chi_txReq_lcrdv = 0;
      dut.chi_txRsp_lcrdv = 0;
      dut.chi_txDat_lcrdv = 0;
      dut.chi_rxSnp_flitV = 0;
      dut.chi_rxRsp_flitV = 0;
      dut.chi_rxDat_flitV = 0;
    } else {
      // Peer grants up to 4 credits on each TX channel while TX is RUN
      bool txRun = (dut.txLinkState == 2);
      dut.chi_txReq_lcrdv = (peerGrantTxCredits && txRun && peerTxReqLent < 4) ? 1 : 0;
      dut.chi_txRsp_lcrdv = (peerGrantTxCredits && txRun && peerTxRspLent < 4) ? 1 : 0;
      dut.chi_txDat_lcrdv = (peerGrantTxCredits && txRun && peerTxDatLent < 4) ? 1 : 0;

      // Peer drives queued RX flits when it holds credits
      dut.chi_rxSnp_flitPend = (dut.rxLinkState == 2 || dut.rxLinkState == 3) ? 1 : 0;
      dut.chi_rxRsp_flitPend = dut.chi_rxSnp_flitPend;
      dut.chi_rxDat_flitPend = dut.chi_rxSnp_flitPend;

      if (!rxSnpQ.empty() && peerRxSnpCred > 0 && (dut.rxLinkState == 2 || dut.rxLinkState == 3)) {
        dut.chi_rxSnp_flitV = 1;
        dut.chi_rxSnp_flit = rxSnpQ.front();
        rxSnpQ.pop_front();
      } else if (peerDeactivating && peerRxSnpCred > 0 && dut.rxLinkState == 3) {
        dut.chi_rxSnp_flitV = 1;
        clear_wide(dut.chi_rxSnp_flit);
      } else {
        dut.chi_rxSnp_flitV = 0;
      }

      if (!rxRspQ.empty() && peerRxRspCred > 0 && (dut.rxLinkState == 2 || dut.rxLinkState == 3)) {
        dut.chi_rxRsp_flitV = 1;
        dut.chi_rxRsp_flit = rxRspQ.front();
        rxRspQ.pop_front();
      } else if (peerDeactivating && peerRxRspCred > 0 && dut.rxLinkState == 3) {
        dut.chi_rxRsp_flitV = 1;
        clear_wide(dut.chi_rxRsp_flit);
      } else {
        dut.chi_rxRsp_flitV = 0;
      }

      if (!rxDatQ.empty() && peerRxDatCred > 0 && (dut.rxLinkState == 2 || dut.rxLinkState == 3)) {
        dut.chi_rxDat_flitV = 1;
        dut.chi_rxDat_flit = rxDatQ.front();
        rxDatQ.pop_front();
      } else if (peerDeactivating && peerRxDatCred > 0 && dut.rxLinkState == 3) {
        dut.chi_rxDat_flitV = 1;
        clear_wide(dut.chi_rxDat_flit);
      } else {
        dut.chi_rxDat_flitV = 0;
      }
    }

    // Drive one-shot cluster datOut/rspOut
    dut.cluster_datOut_valid = drvClDatOutValid ? 1 : 0;
    dut.cluster_datOut_bits_opcode = drvClDatOutOp;
    dut.cluster_datOut_bits_txnId = drvClDatOutTxn;
    dut.cluster_datOut_bits_beat = drvClDatOutBeat;
    dut.cluster_datOut_bits_last = (drvClDatOutBeat == 1) ? 1 : 0;
    dut.cluster_datOut_bits_dirty = drvClDatOutDirty;
    dut.cluster_datOut_bits_mask = drvClDatOutMask;
    clear_wide(dut.cluster_datOut_bits_data);
    for (int i = 0; i < 4; ++i) set_bits(dut.cluster_datOut_bits_data, i * 64, 64, drvClDatOutData[i]);

    dut.cluster_rspOut_valid = drvClRspOutValid ? 1 : 0;
    dut.cluster_rspOut_bits_opcode = drvClRspOutOp;
    dut.cluster_rspOut_bits_dirty = drvClRspOutDirty;

    dut.eval();

    // Observe outputs just BEFORE posedge (sampled at posedge!)
    if (!dut.reset_reset) {
      // Dynamic CHI-E NO_RACE & TXSACTIVE invariants on every cycle
      assert(!(dut.txLinkState == 0 && (dut.rxLinkState == 1 || dut.rxLinkState == 2)) && "NO_RACE TxStop+RxAct/Run!");
      assert(!(dut.txLinkState == 3 && (dut.rxLinkState == 1 || dut.rxLinkState == 2)) && "NO_RACE TxDeact+RxAct/Run!");
      if (dut.txLinkState != 0 || dut.rxLinkState != 0 || dut.chi_txReq_flitV || dut.chi_txRsp_flitV || dut.chi_txDat_flitV || dut.chi_rxSnp_flitV) {
        assert(dut.chi_txSActive && "TXSACTIVE must be high whenever link or flits are active!");
      }
      // Check FLITPEND before FLITV invariant dynamically on every cycle!
      if (dut.chi_txReq_flitV) {
        assert(prevTxReqPend && "TXREQ FLITV without prior FLITPEND!");
        assert(peerTxReqLent > 0 && "TXREQ L-Credit underflow!");
        peerTxReqLent--;
        auto f = unpack_req(dut.chi_txReq_flit);
        if (f.opcode == REQ_LCRD_RET) txReqReturns++;
        else txReqs.push_back(f);
      }
      if (dut.chi_txRsp_flitV) {
        assert(prevTxRspPend && "TXRSP FLITV without prior FLITPEND!");
        assert(peerTxRspLent > 0 && "TXRSP L-Credit underflow!");
        peerTxRspLent--;
        auto f = unpack_rsp(dut.chi_txRsp_flit);
        if (f.opcode == RSP_LCRD_RET) txRspReturns++;
        else txRsps.push_back(f);
      }
      if (dut.chi_txDat_flitV) {
        assert(prevTxDatPend && "TXDAT FLITV without prior FLITPEND!");
        assert(peerTxDatLent > 0 && "TXDAT L-Credit underflow!");
        peerTxDatLent--;
        auto f = unpack_dat(dut.chi_txDat_flit);
        if (f.opcode == DAT_LCRD_RET) txDatReturns++;
        else txDats.push_back(f);
      }

      if (dut.chi_txReq_lcrdv) peerTxReqLent++;
      if (dut.chi_txRsp_lcrdv) peerTxRspLent++;
      if (dut.chi_txDat_lcrdv) peerTxDatLent++;
      assert(peerTxReqLent <= 4 && peerTxRspLent <= 4 && peerTxDatLent <= 4);

      if (dut.chi_rxSnp_lcrdv) peerRxSnpCred++;
      if (dut.chi_rxRsp_lcrdv) peerRxRspCred++;
      if (dut.chi_rxDat_lcrdv) peerRxDatCred++;
      if (dut.chi_rxSnp_flitV) peerRxSnpCred--;
      if (dut.chi_rxRsp_flitV) peerRxRspCred--;
      if (dut.chi_rxDat_flitV) peerRxDatCred--;
      assert(peerRxSnpCred >= 0 && peerRxSnpCred <= 4);
      assert(peerRxRspCred >= 0 && peerRxRspCred <= 4);
      assert(peerRxDatCred >= 0 && peerRxDatCred <= 4);

      if (dut.cluster_datIn_valid && dut.cluster_datIn_ready) {
        ClDatIn d{};
        d.txnId = dut.cluster_datIn_bits_txnId;
        d.beat = dut.cluster_datIn_bits_beat;
        d.last = dut.cluster_datIn_bits_last;
        d.dirty = dut.cluster_datIn_bits_dirty;
        d.exclusiveOk = dut.cluster_datIn_bits_exclusiveOk;
        d.fault = dut.cluster_datIn_bits_fault;
        for (int i = 0; i < 4; ++i) d.data[i] = get_bits(dut.cluster_datIn_bits_data, i * 64, 64);
        clDatIns.push_back(d);
      }
      if (dut.cluster_rspIn_valid && dut.cluster_rspIn_ready) {
        ClRspIn r{};
        r.opcode = dut.cluster_rspIn_bits_opcode;
        r.txnId = dut.cluster_rspIn_bits_txnId;
        r.fault = dut.cluster_rspIn_bits_fault;
        r.exclusiveOk = dut.cluster_rspIn_bits_exclusiveOk;
        clRspIns.push_back(r);
      }
      if (dut.cluster_snp_valid && dut.cluster_snp_ready) {
        ClSnpOut s{};
        s.opcode = dut.cluster_snp_bits_opcode;
        s.addr = dut.cluster_snp_bits_addr;
        s.retToSrc = dut.cluster_snp_bits_retToSrc;
        s.invalidate = dut.cluster_snp_bits_invalidate;
        clSnps.push_back(s);
      }

      prevTxReqPend = dut.chi_txReq_flitPend;
      prevTxRspPend = dut.chi_txRsp_flitPend;
      prevTxDatPend = dut.chi_txDat_flitPend;

      // Update peer TXLINKACTIVEACK after sampling
      if (dut.chi_txLinkActiveReq) {
        dut.chi_txLinkActiveAck = 1;
      } else if (peerTxReqLent == 0 && peerTxRspLent == 0 && peerTxDatLent == 0) {
        dut.chi_txLinkActiveAck = 0;
      }
    } else {
      prevTxReqPend = prevTxRspPend = prevTxDatPend = false;
    }

    // Clear one-shot cluster drives after sampled
    drvClDatOutValid = false;
    drvClRspOutValid = false;

    dut.clock_clock = 1;
    dut.eval();
    dut.clock_clock = 0;
    dut.eval();
    cycle++;
  }

  void reset_and_activate() {
    dut.reset_reset = 1;
    for (int i = 0; i < 4; ++i) tick();
    dut.reset_reset = 0;
    dut.linkEnable = 1;
    dut.chi_rxLinkActiveReq = 1;
    dut.chi_rxSActive = 1;
    for (int i = 0; i < 12; ++i) tick();
    assert(dut.txLinkState == 2 && "TX link failed to reach RUN");
    assert(dut.rxLinkState == 2 && "RX link failed to reach RUN");
    assert(peerTxReqLent == 4 && peerTxRspLent == 4 && peerTxDatLent == 4);
    assert(peerRxSnpCred == 4 && peerRxRspCred == 4 && peerRxDatCred == 4);
  }

  void issue_cluster_req(uint32_t opcode, uint64_t addr, uint32_t txnId, uint32_t size = 6,
                         uint32_t mask = 0xff, uint64_t data = 0, uint32_t atomicOp = 0) {
    dut.cluster_req_valid = 1;
    dut.cluster_req_bits_opcode = opcode;
    dut.cluster_req_bits_addr = addr;
    dut.cluster_req_bits_txnId = txnId;
    dut.cluster_req_bits_size = size;
    dut.cluster_req_bits_mask = mask;
    dut.cluster_req_bits_data = data;
    dut.cluster_req_bits_atomicOp = atomicOp;
    dut.cluster_req_bits_pbmt = 0;
    int guard = 0;
    do {
      dut.eval();
      bool accepted = dut.cluster_req_ready;
      tick();
      if (accepted) break;
      assert(++guard < 50 && "cluster.req stalled unexpectedly");
    } while (true);
    dut.cluster_req_valid = 0;
  }

  void send_cluster_dat_out(uint32_t op, uint32_t txnId, uint32_t beat, const uint64_t data[4],
                            bool dirty = false, uint32_t mask = 0xffffffffU) {
    drvClDatOutValid = true;
    drvClDatOutOp = op;
    drvClDatOutTxn = txnId;
    drvClDatOutBeat = beat;
    drvClDatOutDirty = dirty ? 1 : 0;
    drvClDatOutMask = mask;
    for (int i = 0; i < 4; ++i) drvClDatOutData[i] = data[i];
    tick();
  }

  void send_cluster_rsp_out(uint32_t op, bool dirty = false) {
    drvClRspOutValid = true;
    drvClRspOutOp = op;
    drvClRspOutDirty = dirty ? 1 : 0;
    tick();
  }
};

}  // namespace

int main(int argc, char** argv) {
  Verilated::commandArgs(argc, argv);
  Harness h;
  h.reset_and_activate();

  // -------------------------------------------------------------------------
  // Test 1: 4-MSHR Concurrent Non-Blocking Reads + Out-of-Order DataID + DMT
  // -------------------------------------------------------------------------
  for (uint32_t i = 0; i < 4; ++i) {
    h.issue_cluster_req(i % 2 == 0 ? CL_REQ_READ_SH : CL_REQ_READ_UNIQ,
                        0x80000000ULL + i * 0x100ULL, 0x10 + i);
  }
  for (int i = 0; i < 8; ++i) h.tick();
  assert(h.dut.activeMshrs == 4 && "All 4 MSHRs must be concurrently active");
  assert(h.txReqs.size() == 4 && "All 4 TXREQ flits must be emitted concurrently");
  for (uint32_t i = 0; i < 4; ++i) {
    auto r = h.txReqs.front(); h.txReqs.pop_front();
    assert(r.srcId == RNF_NODE_ID && r.tgtId == HNF_NODE_ID);
    assert(r.txnId == i);
    assert(r.opcode == (i % 2 == 0 ? REQ_READ_SH : REQ_READ_UNIQ));
    assert(r.expCompAck == 1 && r.snpAttr == 1 && r.memAttr == 0xd);
    assert(r.allowRetry == 1 && r.size == 6);
  }

  // Complete MSHR 2 FIRST via DMT from SN-F (srcId = SNF_NODE_ID != homeNid = HNF_NODE_ID)
  // AND send DataID=10 before DataID=00 (critical-word-first out-of-order beats!)
  uint64_t d1[4] = {0x1111, 0x2222, 0x3333, 0x4444};
  uint64_t d0[4] = {0xaaaa, 0xbbbb, 0xcccc, 0xdddd};
  h.rxDatQ.push_back(pack_dat(RNF_NODE_ID, SNF_NODE_ID, /*txnId=*/2, HNF_NODE_ID,
                              DAT_COMP_DATA, RESP_SC, /*dbid=*/0x321, /*dataId=*/2, 0xffffffffU, d1));
  h.rxDatQ.push_back(pack_dat(RNF_NODE_ID, SNF_NODE_ID, /*txnId=*/2, HNF_NODE_ID,
                              DAT_COMP_DATA, RESP_SC, /*dbid=*/0x321, /*dataId=*/0, 0xffffffffU, d0));
  for (int i = 0; i < 10; ++i) h.tick();

  assert(h.clDatIns.size() == 2);
  assert(h.clDatIns[0].txnId == 0x12 && h.clDatIns[0].beat == 1 && h.clDatIns[0].last == 0 && h.clDatIns[0].data[0] == 0x1111);
  assert(h.clDatIns[1].txnId == 0x12 && h.clDatIns[1].beat == 0 && h.clDatIns[1].last == 1 && h.clDatIns[1].data[0] == 0xaaaa);
  h.clDatIns.clear();

  // Verify DMT CompAck went to HNF_NODE_ID (NOT SNF_NODE_ID!) with txnId = 0x321!
  assert(h.txRsps.size() == 1);
  {
    auto ack = h.txRsps.front(); h.txRsps.pop_front();
    assert(ack.opcode == RSP_COMP_ACK);
    assert(ack.tgtId == HNF_NODE_ID && "DMT CompAck MUST target HomeNID, not SN-F SrcID!");
    assert(ack.txnId == 0x321 && "CompAck TxnID MUST match CompData.DBID!");
    assert(ack.srcId == RNF_NODE_ID);
  }
  assert(h.dut.activeMshrs == 3);

  // -------------------------------------------------------------------------
  // Test 2: Split RespSepData + DataSepResp (BOTH orders on MSHRs 0 and 1!)
  // -------------------------------------------------------------------------
  // MSHR 0: RespSepData BEFORE DataSepResp
  h.rxRspQ.push_back(pack_rsp(RNF_NODE_ID, HNF_NODE_ID, /*txnId=*/0, RSP_RESP_SEP, RESP_UC, /*dbid=*/0x110));
  h.rxDatQ.push_back(pack_dat(RNF_NODE_ID, SNF_NODE_ID, /*txnId=*/0, 0, DAT_DATA_SEP, 0, 0, 0, 0xffffffffU, d0));
  h.rxDatQ.push_back(pack_dat(RNF_NODE_ID, SNF_NODE_ID, /*txnId=*/0, 0, DAT_DATA_SEP, 0, 0, 2, 0xffffffffU, d1));

  // MSHR 1: DataSepResp BOTH beats BEFORE RespSepData (held cleanly without stalling rxDat!)
  h.rxDatQ.push_back(pack_dat(RNF_NODE_ID, SNF_NODE_ID, /*txnId=*/1, 0, DAT_DATA_SEP, 0, 0, 0, 0xffffffffU, d0));
  h.rxDatQ.push_back(pack_dat(RNF_NODE_ID, SNF_NODE_ID, /*txnId=*/1, 0, DAT_DATA_SEP, 0, 0, 2, 0xffffffffU, d1));
  for (int i = 0; i < 10; ++i) h.tick();
  h.rxRspQ.push_back(pack_rsp(RNF_NODE_ID, HNF_NODE_ID, /*txnId=*/1, RSP_RESP_SEP, RESP_UD_PD, /*dbid=*/0x111));
  // Also finish MSHR 3 via CompData
  h.rxDatQ.push_back(pack_dat(RNF_NODE_ID, HNF_NODE_ID, /*txnId=*/3, HNF_NODE_ID, DAT_COMP_DATA, RESP_UC, /*dbid=*/0x113, 0, 0xffffffffU, d0));
  h.rxDatQ.push_back(pack_dat(RNF_NODE_ID, HNF_NODE_ID, /*txnId=*/3, HNF_NODE_ID, DAT_COMP_DATA, RESP_UC, /*dbid=*/0x113, 2, 0xffffffffU, d1));
  for (int i = 0; i < 16; ++i) h.tick();

  assert(h.dut.activeMshrs == 0 && "All 4 MSHRs must retire with zero leak");
  assert(h.txRsps.size() == 3);
  bool saw110 = false, saw111 = false, saw113 = false;
  while (!h.txRsps.empty()) {
    auto ack = h.txRsps.front(); h.txRsps.pop_front();
    assert(ack.opcode == RSP_COMP_ACK && ack.tgtId == HNF_NODE_ID);
    if (ack.txnId == 0x110) saw110 = true;
    if (ack.txnId == 0x111) saw111 = true;
    if (ack.txnId == 0x113) saw113 = true;
  }
  assert(saw110 && saw111 && saw113);
  // Check MSHR 1 held final beat got dirty=1, exclusiveOk=1 from late RespSepData!
  bool sawM1LastDirty = false;
  for (auto& d : h.clDatIns) {
    if (d.txnId == 0x11 && d.last == 1 && d.dirty == 1 && d.exclusiveOk == 1) sawM1LastDirty = true;
  }
  assert(sawM1LastDirty && "Split DataSepResp before RespSepData must deliver exact dirty/exclusiveOk!");
  h.clDatIns.clear();

  // -------------------------------------------------------------------------
  // Test 3: True DCT Snoopee (SnpUniqueFwd dirty ret=0 & ret=1, SnpSharedFwd hit/miss, SnpOnceFwd)
  // -------------------------------------------------------------------------
  // 3a: SnpUniqueFwd dirty hit, retToSrc=0 -> CompData(UD_PD, DS=0010) to PEER + SnpRespFwded(I, Fwd=UD_PD) to HNF
  h.rxSnpQ.push_back(pack_snp(HNF_NODE_ID, /*txnId=*/0x200, PEER_NODE_ID, /*fwdTxnId=*/0x77,
                              SNP_UNIQUE_FWD, 0x80002000ULL, /*retToSrc=*/false));
  for (int i = 0; i < 6; ++i) h.tick();
  assert(h.clSnps.size() == 1);
  assert(h.clSnps.front().addr == 0x80002000ULL && h.clSnps.front().retToSrc && h.clSnps.front().invalidate);
  h.clSnps.pop_front();

  uint64_t dct0[4] = {0xdeadbeef00000001ULL, 0xdeadbeef00000002ULL, 0xdeadbeef00000003ULL, 0xdeadbeef00000004ULL};
  uint64_t dct1[4] = {0xcafebabe00000005ULL, 0xcafebabe00000006ULL, 0xcafebabe00000007ULL, 0xcafebabe00000008ULL};
  uint64_t tStart = h.cycle;
  h.send_cluster_dat_out(CL_DAT_FWD, 0, 0, dct0, /*dirty=*/true);
  h.send_cluster_dat_out(CL_DAT_FWD, 0, 1, dct1, /*dirty=*/true);
  h.send_cluster_rsp_out(CL_RSP_SNP_DIRTY, /*dirty=*/true);
  uint64_t dctLat = 0;
  for (int i = 0; i < 10; ++i) {
    h.tick();
    if (h.txDats.size() == 2 && h.txRsps.size() == 1 && dctLat == 0) {
      dctLat = h.cycle - tStart;
    }
  }
  assert(h.txDats.size() == 2 && "DCT SnpUniqueFwd(ret=0) emits exactly 2 CompData beats (0 data to HN-F!)");
  assert(dctLat > 0 && dctLat <= 8 && "DCT C2C forwarding must complete with low cycle latency");
  for (int b = 0; b < 2; ++b) {
    auto f = h.txDats.front(); h.txDats.pop_front();
    assert(f.opcode == DAT_COMP_DATA);
    assert(f.tgtId == PEER_NODE_ID && f.txnId == 0x77);
    assert(f.homeNid == HNF_NODE_ID && f.dbid == 0x200);
    assert(f.resp == RESP_UD_PD && f.dataSource == 0x2);
    assert(f.dataId == uint32_t(b * 2) && f.be == 0x0U);
    assert(f.data[0] == (b == 0 ? dct0[0] : dct1[0]));
  }
  assert(h.txRsps.size() == 1);
  {
    auto r = h.txRsps.front(); h.txRsps.pop_front();
    assert(r.opcode == RSP_SNP_FWDED && r.tgtId == HNF_NODE_ID && r.txnId == 0x200);
    assert(r.resp == RESP_I && r.fwdState == RESP_UD_PD);
  }

  // 3b: SnpUniqueFwd dirty hit, retToSrc=1 -> CompData(UC) to PEER + SnpRespDataFwded(I_PD, DS=0_UC) to HNF
  h.rxSnpQ.push_back(pack_snp(HNF_NODE_ID, 0x201, PEER_NODE_ID, 0x78, SNP_UNIQUE_FWD, 0x80002040ULL, /*retToSrc=*/true));
  for (int i = 0; i < 6; ++i) h.tick();
  assert(h.clSnps.size() == 1); h.clSnps.pop_front();
  h.send_cluster_dat_out(CL_DAT_FWD, 0, 0, dct0, true);
  h.send_cluster_dat_out(CL_DAT_FWD, 0, 1, dct1, true);
  h.send_cluster_rsp_out(CL_RSP_SNP_DIRTY, true);
  for (int i = 0; i < 12; ++i) h.tick();
  assert(h.txDats.size() == 4 && h.txRsps.empty());
  for (int b = 0; b < 2; ++b) {
    auto f = h.txDats.front(); h.txDats.pop_front();
    assert(f.opcode == DAT_COMP_DATA && f.tgtId == PEER_NODE_ID && f.txnId == 0x78 && f.resp == RESP_UC && f.dataSource == 0x2);
  }
  for (int b = 0; b < 2; ++b) {
    auto f = h.txDats.front(); h.txDats.pop_front();
    assert(f.opcode == DAT_SNP_FWDED && f.tgtId == HNF_NODE_ID && f.txnId == 0x201 && f.resp == RESP_I_PD && f.dataSource == RESP_UC);
  }

  // 3c: SnpSharedFwd clean hit (retToSrc=0) -> CompData(SC) + SnpRespFwded(SC, Fwd=SC)
  h.rxSnpQ.push_back(pack_snp(HNF_NODE_ID, 0x202, PEER_NODE_ID, 0x79, SNP_SHARED_FWD, 0x80002080ULL, false));
  for (int i = 0; i < 6; ++i) h.tick();
  assert(h.clSnps.size() == 1 && !h.clSnps.front().invalidate); h.clSnps.pop_front();
  h.send_cluster_dat_out(CL_DAT_FWD, 0, 0, dct0, false);
  h.send_cluster_dat_out(CL_DAT_FWD, 0, 1, dct1, false);
  h.send_cluster_rsp_out(CL_RSP_SNPS, false);
  for (int i = 0; i < 10; ++i) h.tick();
  assert(h.txDats.size() == 2 && h.txRsps.size() == 1);
  assert(h.txDats[0].opcode == DAT_COMP_DATA && h.txDats[0].resp == RESP_SC && h.txDats[0].dataId == 0);
  assert(h.txDats[1].opcode == DAT_COMP_DATA && h.txDats[1].resp == RESP_SC && h.txDats[1].dataId == 2);
  h.txDats.clear();
  assert(h.txRsps[0].opcode == RSP_SNP_FWDED && h.txRsps[0].resp == RESP_SC && h.txRsps[0].fwdState == RESP_SC);
  h.txRsps.clear();

  // 3d: SnpSharedFwd miss -> NO CompData, SnpResp(I) back to HN-F
  h.rxSnpQ.push_back(pack_snp(HNF_NODE_ID, 0x203, PEER_NODE_ID, 0x7a, SNP_SHARED_FWD, 0x800020c0ULL, false));
  for (int i = 0; i < 6; ++i) h.tick();
  assert(h.clSnps.size() == 1); h.clSnps.pop_front();
  h.send_cluster_rsp_out(CL_RSP_SNPI, false);
  for (int i = 0; i < 8; ++i) h.tick();
  assert(h.txDats.empty() && h.txRsps.size() == 1);
  assert(h.txRsps[0].opcode == RSP_SNP_RESP && h.txRsps[0].resp == RESP_I && h.txRsps[0].txnId == 0x203);
  h.txRsps.clear();

  // 3e: SnpOnceFwd clean hit -> CompData(I) + SnpRespFwded(SC, Fwd=I)
  h.rxSnpQ.push_back(pack_snp(HNF_NODE_ID, 0x204, PEER_NODE_ID, 0x7b, SNP_ONCE_FWD, 0x80002100ULL, false));
  for (int i = 0; i < 6; ++i) h.tick();
  assert(h.clSnps.size() == 1); h.clSnps.pop_front();
  h.send_cluster_dat_out(CL_DAT_FWD, 0, 0, dct0, false);
  h.send_cluster_dat_out(CL_DAT_FWD, 0, 1, dct1, false);
  h.send_cluster_rsp_out(CL_RSP_SNPS, false);
  for (int i = 0; i < 10; ++i) h.tick();
  assert(h.txDats.size() == 2 && h.txDats[0].resp == RESP_I && h.txRsps.size() == 1);
  assert(h.txRsps[0].opcode == RSP_SNP_FWDED && h.txRsps[0].resp == RESP_SC && h.txRsps[0].fwdState == RESP_I);
  h.txDats.clear(); h.txRsps.clear();

  // 3f: SnpMakeInvalid dirty -> discards data, emits SnpResp(I) only
  h.rxSnpQ.push_back(pack_snp(HNF_NODE_ID, 0x205, 0, 0, SNP_MAKE_INV, 0x80002140ULL, false));
  for (int i = 0; i < 6; ++i) h.tick();
  assert(h.clSnps.size() == 1 && !h.clSnps.front().retToSrc && h.clSnps.front().invalidate); h.clSnps.pop_front();
  h.send_cluster_dat_out(CL_DAT_SNP, 0, 0, dct0, true);
  h.send_cluster_dat_out(CL_DAT_SNP, 0, 1, dct1, true);
  h.send_cluster_rsp_out(CL_RSP_SNP_DIRTY, true);
  for (int i = 0; i < 8; ++i) h.tick();
  assert(h.txDats.empty() && h.txRsps.size() == 1 && h.txRsps[0].opcode == RSP_SNP_RESP && h.txRsps[0].resp == RESP_I);
  h.txRsps.clear();

  // -------------------------------------------------------------------------
  // Test 4: Split DBIDResp + Comp WriteBackFull
  // -------------------------------------------------------------------------
  h.issue_cluster_req(CL_REQ_WB_FULL, 0x80003000ULL, 0x21);
  h.send_cluster_dat_out(CL_DAT_CB_WR, 0x21, 0, dct0, true);
  h.send_cluster_dat_out(CL_DAT_CB_WR, 0x21, 1, dct1, true);
  for (int i = 0; i < 6; ++i) h.tick();
  assert(h.txReqs.size() == 1 && h.txReqs.front().opcode == REQ_WB_FULL && h.txReqs.front().expCompAck == 0);
  uint32_t wbTxn = h.txReqs.front().txnId;
  h.txReqs.pop_front();
  assert(h.txDats.empty() && "CopyBackWrData must NOT be sent before DBIDResp!");

  // Send DBIDResp first (split!)
  h.rxRspQ.push_back(pack_rsp(RNF_NODE_ID, HNF_NODE_ID, wbTxn, RSP_DBID, 0, /*dbid=*/0x444));
  for (int i = 0; i < 8; ++i) h.tick();
  assert(h.txDats.size() == 2 && "2-beat CopyBackWrData must fire after DBIDResp!");
  assert(h.txDats[0].opcode == DAT_CB_WR && h.txDats[0].txnId == 0x444 && h.txDats[0].resp == RESP_UD_PD && h.txDats[0].dataId == 0);
  assert(h.txDats[1].opcode == DAT_CB_WR && h.txDats[1].txnId == 0x444 && h.txDats[1].resp == RESP_UD_PD && h.txDats[1].dataId == 2);
  h.txDats.clear();
  assert(h.clRspIns.empty() && "cluster.rspIn must wait for split Comp!");

  // Send separate Comp (with dbid=0!)
  h.rxRspQ.push_back(pack_rsp(RNF_NODE_ID, HNF_NODE_ID, wbTxn, RSP_COMP, RESP_I, /*dbid=*/0));
  for (int i = 0; i < 8; ++i) h.tick();
  assert(h.clRspIns.size() == 1 && h.clRspIns[0].opcode == CL_RSP_WR_RESP && h.clRspIns[0].txnId == 0x21);
  h.clRspIns.clear();
  assert(h.dut.activeMshrs == 0);

  // -------------------------------------------------------------------------
  // Test 5: Same-Address Req-vs-Snp Hazards (Read + CopyBack Cancel!)
  // -------------------------------------------------------------------------
  // 5a: Snoop arrives while ReadShared is waiting for CompData -> must NOT deadlock!
  h.issue_cluster_req(CL_REQ_READ_SH, 0x80004000ULL, 0x22);
  for (int i = 0; i < 6; ++i) h.tick();
  uint32_t hazRdTxn = h.txReqs.front().txnId;
  h.txReqs.pop_front();
  h.rxSnpQ.push_back(pack_snp(HNF_NODE_ID, 0x250, 0, 0, SNP_UNIQUE, 0x80004000ULL, false));
  for (int i = 0; i < 6; ++i) h.tick();
  assert(h.clSnps.size() == 1 && "Snoop must probe cluster immediately without waiting for Read CompData!");
  h.clSnps.pop_front();
  h.send_cluster_rsp_out(CL_RSP_SNPI, false);
  for (int i = 0; i < 6; ++i) h.tick();
  assert(h.txRsps.size() == 1 && h.txRsps[0].opcode == RSP_SNP_RESP && h.txRsps[0].txnId == 0x250);
  h.txRsps.clear();
  // Now complete ReadShared
  h.rxDatQ.push_back(pack_dat(RNF_NODE_ID, HNF_NODE_ID, hazRdTxn, HNF_NODE_ID, DAT_COMP_DATA, RESP_SC, 0x555, 0, 0xffffffffU, d0));
  h.rxDatQ.push_back(pack_dat(RNF_NODE_ID, HNF_NODE_ID, hazRdTxn, HNF_NODE_ID, DAT_COMP_DATA, RESP_SC, 0x555, 2, 0xffffffffU, d1));
  for (int i = 0; i < 10; ++i) h.tick();
  assert(h.txRsps.size() == 1 && h.txRsps[0].opcode == RSP_COMP_ACK && h.txRsps[0].txnId == 0x555);
  h.txRsps.clear(); h.clDatIns.clear();
  assert(h.dut.activeMshrs == 0);

  // 5b: DCT Snoop arrives for SAME line as pending WriteBackFull (!gotDbid) -> cancel WB + DCT from buffer!
  h.issue_cluster_req(CL_REQ_WB_FULL, 0x80005000ULL, 0x23);
  h.send_cluster_dat_out(CL_DAT_CB_WR, 0x23, 0, dct0, true);
  h.send_cluster_dat_out(CL_DAT_CB_WR, 0x23, 1, dct1, true);
  for (int i = 0; i < 6; ++i) h.tick();
  uint32_t wbHazTxn = h.txReqs.front().txnId;
  h.txReqs.pop_front();
  h.rxSnpQ.push_back(pack_snp(HNF_NODE_ID, 0x260, PEER_NODE_ID, 0x88, SNP_UNIQUE_FWD, 0x80005000ULL, false));
  for (int i = 0; i < 10; ++i) h.tick();
  assert(h.clSnps.empty() && "Pending WB snoop hit serviced directly from buffered dirty line!");
  assert(h.txDats.size() == 2 && h.txDats[0].opcode == DAT_COMP_DATA && h.txDats[0].tgtId == PEER_NODE_ID && h.txDats[0].resp == RESP_UD_PD);
  assert(h.txRsps.size() == 1 && h.txRsps[0].opcode == RSP_SNP_FWDED && h.txRsps[0].txnId == 0x260);
  h.txDats.clear(); h.txRsps.clear();
  // Now CompDBIDResp arrives -> cancelled CopyBackWrData (Resp=I, BE=0)
  h.rxRspQ.push_back(pack_rsp(RNF_NODE_ID, HNF_NODE_ID, wbHazTxn, RSP_COMP_DBID, RESP_I, 0x666));
  for (int i = 0; i < 10; ++i) h.tick();
  assert(h.txDats.size() == 2);
  assert(h.txDats[0].opcode == DAT_CB_WR && h.txDats[0].resp == RESP_I && h.txDats[0].be == 0 && h.txDats[0].dataId == 0);
  assert(h.txDats[1].opcode == DAT_CB_WR && h.txDats[1].resp == RESP_I && h.txDats[1].be == 0 && h.txDats[1].dataId == 2);
  h.txDats.clear(); h.clRspIns.clear();
  assert(h.dut.activeMshrs == 0);

  // -------------------------------------------------------------------------
  // Test 6: RetryAck + PCrdGrant, Non-Cacheable Ptl, AtomicLoadAdd, CleanUnique
  // -------------------------------------------------------------------------
  h.issue_cluster_req(CL_REQ_CLEAN_UNIQ, 0x80006000ULL, 0x24);
  for (int i = 0; i < 6; ++i) h.tick();
  uint32_t cuTxn = h.txReqs.front().txnId;
  assert(h.txReqs.front().opcode == REQ_CLEAN_UNIQ && h.txReqs.front().allowRetry == 1);
  h.txReqs.pop_front();
  // Issue RetryAck(pCrdType=5) then PCrdGrant(pCrdType=5)
  h.rxRspQ.push_back(pack_rsp(RNF_NODE_ID, HNF_NODE_ID, cuTxn, RSP_RETRY_ACK, 0, 0, /*pCrdType=*/5));
  for (int i = 0; i < 6; ++i) h.tick();
  h.rxRspQ.push_back(pack_rsp(RNF_NODE_ID, HNF_NODE_ID, 0, RSP_PCRD_GRANT, 0, 0, /*pCrdType=*/5));
  for (int i = 0; i < 8; ++i) h.tick();
  assert(h.txReqs.size() == 1);
  assert(h.txReqs.front().opcode == REQ_CLEAN_UNIQ && h.txReqs.front().allowRetry == 0 && h.txReqs.front().pCrdType == 5);
  h.txReqs.pop_front();
  h.rxRspQ.push_back(pack_rsp(RNF_NODE_ID, HNF_NODE_ID, cuTxn, RSP_COMP, RESP_UC, 0x777));
  for (int i = 0; i < 8; ++i) h.tick();
  assert(h.clRspIns.size() == 1 && h.clRspIns[0].opcode == CL_RSP_COMP && h.clRspIns[0].exclusiveOk == 1);
  assert(h.txRsps.size() == 1 && h.txRsps[0].opcode == RSP_COMP_ACK && h.txRsps[0].txnId == 0x777);
  h.clRspIns.clear(); h.txRsps.clear();

  // WriteNoSnpPtl (partial 4B mask=0x0f at offset +0x28 -> DataID=2'b10, CCID=2'b10, TraceTag=0, unmasked bytes zeroed!)
  h.issue_cluster_req(CL_REQ_WR_NOSNP, 0x10000028ULL, 0x25, /*size=*/3, /*mask=*/0x0f, 0xfeedfaceULL);
  uint64_t ptlD[4] = {0xfeedface12345678ULL, 0, 0, 0};
  h.send_cluster_dat_out(CL_DAT_NCB_WR, 0x25, 0, ptlD, false, 0x0f);
  for (int i = 0; i < 6; ++i) h.tick();
  assert(h.txReqs.size() == 1 && h.txReqs.front().opcode == REQ_WR_NOSNP_PTL && h.txReqs.front().snpAttr == 0);
  uint32_t wrPtlTxn = h.txReqs.front().txnId;
  h.txReqs.pop_front();
  // Send CompDBIDResp with TraceTag=1 -> WDAT.TraceTag must still match REQ.TraceTag (0)!
  h.rxRspQ.push_back(pack_rsp(RNF_NODE_ID, HNF_NODE_ID, wrPtlTxn, RSP_COMP_DBID, RESP_I, 0x888, 0, /*traceTag=*/true));
  for (int i = 0; i < 8; ++i) h.tick();
  assert(h.txDats.size() == 1);
  assert(h.txDats[0].opcode == DAT_NCB_WR && h.txDats[0].dataId == 2 && h.txDats[0].ccid == 2 && h.txDats[0].traceTag == 0);
  assert(h.txDats[0].be == 0x00000f00U && h.txDats[0].data[1] == 0x0000000012345678ULL);
  h.txDats.clear(); h.clRspIns.clear();

  // ReadNoSnp (8B at offset +0x30 -> lane 2 extraction)
  h.issue_cluster_req(CL_REQ_RD_NOSNP, 0x10000030ULL, 0x26, /*size=*/3);
  for (int i = 0; i < 6; ++i) h.tick();
  assert(h.txReqs.size() == 1 && h.txReqs.front().opcode == REQ_READ_NOSNP && h.txReqs.front().snpAttr == 0);
  uint32_t rdNsTxn = h.txReqs.front().txnId;
  h.txReqs.pop_front();
  h.rxDatQ.push_back(pack_dat(RNF_NODE_ID, SNF_NODE_ID, rdNsTxn, HNF_NODE_ID, DAT_COMP_DATA, RESP_I, 0, 2, 0x00ff0000U, dct1));
  for (int i = 0; i < 8; ++i) h.tick();
  assert(h.clDatIns.size() == 1 && h.clDatIns[0].data[0] == dct1[2] && h.txRsps.empty());
  h.clDatIns.clear();

  // AtomicLoadAdd (8B at offset +0x08 -> DBIDResp + NonCopyBackWrData + CompData)
  h.issue_cluster_req(CL_REQ_ATOMIC, 0x80007008ULL, 0x27, /*size=*/3, /*mask=*/0xff, 0x42ULL, /*atomicOp=*/0);
  for (int i = 0; i < 6; ++i) h.tick();
  assert(h.txReqs.size() == 1 && h.txReqs.front().opcode == REQ_ATOMIC_LD_ADD && h.txReqs.front().memAttr == 0x0);
  uint32_t amoTxn = h.txReqs.front().txnId;
  h.txReqs.pop_front();
  h.rxRspQ.push_back(pack_rsp(RNF_NODE_ID, HNF_NODE_ID, amoTxn, RSP_DBID, 0, 0x999, 0, /*traceTag=*/true));
  h.rxDatQ.push_back(pack_dat(RNF_NODE_ID, HNF_NODE_ID, amoTxn, HNF_NODE_ID, DAT_COMP_DATA, RESP_I, 0, 0, 0x0000ff00U, dct0));
  for (int i = 0; i < 10; ++i) h.tick();
  assert(h.txDats.size() == 1 && h.txDats[0].opcode == DAT_NCB_WR && h.txDats[0].txnId == 0x999);
  assert(h.txDats[0].ccid == 0 && h.txDats[0].traceTag == 0 && h.txDats[0].be == 0x0000ff00U && h.txDats[0].data[1] == 0x42ULL);
  assert(h.clDatIns.size() == 1 && h.clDatIns[0].data[0] == dct0[1]);
  h.txDats.clear(); h.clDatIns.clear();

  // AtomicCompare with size=4 (clamped to size=3 = 8B, full aligned 8B BE even when mask=0x0f!)
  h.issue_cluster_req(CL_REQ_ATOMIC, 0x80007018ULL, 0x28, /*size=*/4, /*mask=*/0x0f, 0x1122334455667788ULL, /*atomicOp=*/0x18);
  for (int i = 0; i < 6; ++i) h.tick();
  assert(h.txReqs.size() == 1 && h.txReqs.front().opcode == REQ_ATOMIC_CMP && h.txReqs.front().size == 3);
  uint32_t cmpTxn = h.txReqs.front().txnId;
  h.txReqs.pop_front();
  h.rxRspQ.push_back(pack_rsp(RNF_NODE_ID, HNF_NODE_ID, cmpTxn, RSP_DBID, 0, 0x99a));
  h.rxDatQ.push_back(pack_dat(RNF_NODE_ID, HNF_NODE_ID, cmpTxn, HNF_NODE_ID, DAT_COMP_DATA, RESP_I, 0, 0, 0xff000000U, dct0));
  for (int i = 0; i < 10; ++i) h.tick();
  assert(h.txDats.size() == 1 && h.txDats[0].opcode == DAT_NCB_WR && h.txDats[0].ccid == 1 && h.txDats[0].be == 0xff000000U);
  assert(h.txDats[0].data[3] == 0x1122334455667788ULL && h.clDatIns.size() == 1);
  h.txDats.clear(); h.clDatIns.clear();

  // SnpQuery hitting pending WriteBackFull -> must NOT emit SnpRespData and must NOT cancel WB!
  h.issue_cluster_req(CL_REQ_WB_FULL, 0x80008000ULL, 0x29);
  h.send_cluster_dat_out(CL_DAT_CB_WR, 0x29, 0, dct0, true);
  h.send_cluster_dat_out(CL_DAT_CB_WR, 0x29, 1, dct1, true);
  for (int i = 0; i < 6; ++i) h.tick();
  uint32_t wbQTxn = h.txReqs.front().txnId;
  h.txReqs.pop_front();
  h.rxSnpQ.push_back(pack_snp(HNF_NODE_ID, 0x270, 0, 0, SNP_QUERY, 0x80008000ULL, false));
  h.rxSnpQ.push_back(pack_snp(HNF_NODE_ID, 0x271, 0, 0, SNP_DVM_OP, 0x0ULL, false));
  for (int i = 0; i < 12; ++i) h.tick();
  assert(h.txDats.empty() && "SnpQuery and SnpDVMOp must NEVER emit SnpRespData!");
  assert(h.txRsps.size() == 2);
  assert(h.txRsps[0].opcode == RSP_SNP_RESP && h.txRsps[0].txnId == 0x270 && h.txRsps[0].resp == RESP_UC);
  assert(h.txRsps[1].opcode == RSP_SNP_RESP && h.txRsps[1].txnId == 0x271 && h.txRsps[1].resp == RESP_I);
  h.txRsps.clear();
  // Confirm pending WB was NOT cancelled by SnpQuery (still sends dirty CopyBackWrData UD_PD!)
  h.rxRspQ.push_back(pack_rsp(RNF_NODE_ID, HNF_NODE_ID, wbQTxn, RSP_COMP_DBID, RESP_I, 0x670));
  for (int i = 0; i < 10; ++i) h.tick();
  assert(h.txDats.size() == 2 && h.txDats[0].opcode == DAT_CB_WR && h.txDats[0].resp == RESP_UD_PD && h.txDats[0].be == 0xffffffffU);
  h.txDats.clear(); h.clRspIns.clear();
  assert(h.dut.activeMshrs == 0);

  // -------------------------------------------------------------------------
  // Test 7: Clean Link Deactivation (RUN -> DEACTIVATE -> STOP with LCrdReturn)
  // -------------------------------------------------------------------------
  h.peerGrantTxCredits = false;
  h.peerDeactivating = true;
  h.dut.linkEnable = 0;
  h.dut.chi_rxLinkActiveReq = 0;
  h.dut.chi_rxSActive = 0;
  for (int i = 0; i < 30; ++i) h.tick();
  assert(h.dut.txLinkState == 0 && "TX link failed to deactivate cleanly to STOP");
  assert(h.dut.rxLinkState == 0 && "RX link failed to deactivate cleanly to STOP");
  assert(h.peerTxReqLent == 0 && h.peerTxRspLent == 0 && h.peerTxDatLent == 0);
  assert(h.peerRxSnpCred == 0 && h.peerRxRspCred == 0 && h.peerRxDatCred == 0);
  assert(h.txReqReturns == 4 && h.txRspReturns == 4 && h.txDatReturns == 4);

  std::cout << "PASS CHI-E RN-F Verilator simulation (cycles=" << h.cycle
            << ", dct_c2c_lat=" << dctLat << ")\n";
  return 0;
}
"""


def _stage_rnf_sv(base_dir: Path) -> Path:
    """Elaborate DitDahA1ChiRnf once per test session (reusing pre-staged SV if set)."""
    staged = os.environ.get("DITDAH_CHI_RNF_SV_DIR")
    if staged and (Path(staged) / "DitDahA1ChiRnf.sv").is_file():
        return Path(staged).resolve()
    return elaborate_chi_rnf(base_dir, formal_layers=True)


@pytest.fixture(scope="module")
def rnf_sv_dir(tmp_path_factory: pytest.TempPathFactory) -> Path:
    return _stage_rnf_sv(tmp_path_factory.mktemp("chi_rnf_elab"))


def test_chi_rnf_elaboration_and_verilator_lint(rnf_sv_dir: Path) -> None:
    verilator_lint_rnf(rnf_sv_dir)
    sv_text = (rnf_sv_dir / "DitDahA1ChiRnf.sv").read_text()
    assert re.search(r"\[134:0\]\s+chi_txReq_flit", sv_text), "TXREQ flit width must be 135 bits"
    assert re.search(r"\[95:0\]\s+chi_rxSnp_flit", sv_text), "RXSNP flit width must be 96 bits"
    assert re.search(r"\[64:0\]\s+chi_txRsp_flit", sv_text), "TXRSP flit width must be 65 bits"
    assert re.search(r"\[369:0\]\s+chi_txDat_flit", sv_text), "TXDAT flit width must be 370 bits"
    assert (rnf_sv_dir / "formal" / "DitDahA1ChiRnf_Formal_Safety.sv").is_file()
    assert (rnf_sv_dir / "formal" / "DitDahA1ChiRnf_Formal_Assume.sv").is_file()
    assert (rnf_sv_dir / "formal" / "DitDahA1ChiRnf_Formal_Cover.sv").is_file()


def test_chi_rnf_sby_unbounded_formal_and_negative_mutant(rnf_sv_dir: Path, tmp_path: Path) -> None:
    res = run_chi_rnf_sby(tmp_path / "sby-rnf", prove_depth=10, cover_depth=24, sv_dir=rnf_sv_dir)
    assert res["verilatorLint"] == "PASS"
    by_tag = {t["tag"]: t for t in res["tasks"]}
    assert by_tag["chi_rnf_prove"]["status"] == "PASS"
    assert by_tag["chi_rnf_prove"]["solver_status"] == "PASS"
    assert by_tag["chi_rnf_cover"]["status"] == "PASS"
    assert by_tag["chi_rnf_cover"]["solver_status"] == "PASS"
    assert by_tag["chi_rnf_neg_txreq_underflow"]["status"] == "CAUGHT"
    assert by_tag["chi_rnf_neg_txreq_underflow"]["solver_status"] == "FAIL"


def test_chi_rnf_verilator_behavioral_and_dct_performance(rnf_sv_dir: Path, tmp_path: Path) -> None:
    sim_dir = tmp_path / "verilator_sim"
    sim_dir.mkdir(parents=True, exist_ok=True)
    cpp_path = sim_dir / "sim_main.cpp"
    cpp_path.write_text(SIM_CPP)

    filelist = [line.strip() for line in (rnf_sv_dir / "filelist.f").read_text().splitlines() if line.strip()]
    sv_paths = [str(rnf_sv_dir / name) for name in filelist]

    subprocess.run(
        [
            "verilator",
            "--cc",
            "--exe",
            "--build",
            "-j",
            "4",
            "-Wall",
            "--top-module",
            "DitDahA1ChiRnf",
            "--Mdir",
            str(sim_dir / "obj_dir"),
            "-o",
            str(sim_dir / "sim_chi_rnf"),
            *sv_paths,
            str(cpp_path),
        ],
        check=True,
    )

    proc = subprocess.run([str(sim_dir / "sim_chi_rnf")], capture_output=True, text=True, check=True)
    assert "PASS CHI-E RN-F Verilator simulation" in proc.stdout, proc.stdout + proc.stderr
