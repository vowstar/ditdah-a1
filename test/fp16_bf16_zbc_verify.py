#!/usr/bin/env python3
# SPDX-FileCopyrightText: 2026 Huang Rui <vowstar@gmail.com>
# SPDX-License-Identifier: MIT
"""Differential verification, timing-invariance, formal, and logic-depth suite
for scalar Zbc/Zfh/Zfbfmin and vector Zvfh/Zvfbfmin/Zvfbfwma extensions."""

from __future__ import annotations

import argparse
from fractions import Fraction
import json
import math
import os
from pathlib import Path
import random
import re
import shlex
import subprocess
import sys
import tempfile

# ---------------------------------------------------------------------------
# Exact IEEE-754 arbitrary-precision golden oracle (RISC-V tininess after rounding)
# ---------------------------------------------------------------------------

FMT_FP16 = (5, 11)
FMT_BF16 = (8, 8)
FMT_FP32 = (8, 24)
FMT_FP64 = (11, 53)

FLAG_NX = 0x01
FLAG_UF = 0x02
FLAG_OF = 0x04
FLAG_DZ = 0x08
FLAG_NV = 0x10

RSQRT7_TABLE = [
    52, 51, 50, 48, 47, 46, 44, 43, 42, 41, 40, 39, 38, 36, 35, 34,
    33, 32, 31, 30, 30, 29, 28, 27, 26, 25, 24, 23, 23, 22, 21, 20,
    19, 19, 18, 17, 16, 16, 15, 14, 14, 13, 12, 12, 11, 10, 10, 9,
    9, 8, 7, 7, 6, 6, 5, 4, 4, 3, 3, 2, 2, 1, 1, 0,
    127, 125, 123, 121, 119, 118, 116, 114, 113, 111, 109, 108, 106, 105, 103, 102,
    100, 99, 97, 96, 95, 93, 92, 91, 90, 88, 87, 86, 85, 84, 83, 82,
    80, 79, 78, 77, 76, 75, 74, 73, 72, 71, 70, 70, 69, 68, 67, 66,
    65, 64, 63, 63, 62, 61, 60, 59, 59, 58, 57, 56, 56, 55, 54, 53,
]

REC7_TABLE = [
    127, 125, 123, 121, 119, 117, 116, 114, 112, 110, 109, 107, 105, 104, 102, 100,
    99, 97, 96, 94, 93, 91, 90, 88, 87, 85, 84, 83, 81, 80, 79, 77,
    76, 75, 74, 72, 71, 70, 69, 68, 66, 65, 64, 63, 62, 61, 60, 59,
    58, 57, 56, 55, 54, 53, 52, 51, 50, 49, 48, 47, 46, 45, 44, 43,
    42, 41, 40, 40, 39, 38, 37, 36, 35, 35, 34, 33, 32, 31, 31, 30,
    29, 28, 28, 27, 26, 25, 25, 24, 23, 23, 22, 21, 21, 20, 19, 19,
    18, 17, 17, 16, 15, 15, 14, 14, 13, 12, 12, 11, 11, 10, 9, 9,
    8, 8, 7, 7, 6, 5, 5, 4, 4, 3, 3, 2, 2, 1, 1, 0,
]


def canon_nan(fmt: tuple[int, int]) -> int:
    e, s = fmt
    f = s - 1
    return (((1 << e) - 1) << f) | (1 << (f - 1))


def pack_inf(fmt: tuple[int, int], sign: int) -> int:
    e, s = fmt
    f = s - 1
    return (sign << (e + f)) | (((1 << e) - 1) << f)


def pack_max_finite(fmt: tuple[int, int], sign: int) -> int:
    e, s = fmt
    f = s - 1
    return (sign << (e + f)) | ((((1 << e) - 2) << f) | ((1 << f) - 1))


def pack_zero(fmt: tuple[int, int], sign: int) -> int:
    e, s = fmt
    return sign << (e + s - 1)


def unpack_fp(fmt: tuple[int, int], bits: int):
    e, s = fmt
    f = s - 1
    bias = (1 << (e - 1)) - 1
    sign = (bits >> (e + f)) & 1
    exp = (bits >> f) & ((1 << e) - 1)
    frac = bits & ((1 << f) - 1)
    if exp == (1 << e) - 1:
        if frac == 0:
            return ("inf", sign, None)
        is_snan = ((frac >> (f - 1)) & 1) == 0
        return ("snan" if is_snan else "qnan", sign, None)
    if exp == 0:
        if frac == 0:
            return ("zero", sign, Fraction(0))
        val = Fraction(frac, 1 << (f + bias - 1))
        return ("finite", sign, -val if sign else val)
    num = (1 << f) | frac
    shift = exp - bias - f
    val = Fraction(num << shift, 1) if shift >= 0 else Fraction(num, 1 << (-shift))
    return ("finite", sign, -val if sign else val)


def _floor_log2_pos(x: Fraction) -> int:
    p, q = x.numerator, x.denominator
    k = p.bit_length() - q.bit_length()
    if k >= 0:
        if p < (q << k):
            k -= 1
    else:
        if (p << (-k)) < q:
            k -= 1
    return k


def _round_unsigned_ratio(scaled: Fraction, sign: int, rm: int) -> tuple[int, bool]:
    q, rem = divmod(scaled.numerator, scaled.denominator)
    if rem == 0:
        return q, False
    twice_rem = rem * 2
    denom = scaled.denominator
    if rm == 0:  # RNE
        inc = (twice_rem > denom) or (twice_rem == denom and (q & 1) == 1)
    elif rm == 1:  # RTZ
        inc = False
    elif rm == 2:  # RDN
        inc = sign == 1
    elif rm == 3:  # RUP
        inc = sign == 0
    elif rm == 4:  # RMM
        inc = twice_rem >= denom
    elif rm == 6:  # ROD
        inc = False
        q |= 1
    else:
        raise ValueError(f"Unsupported rounding mode {rm}")
    return (q + 1 if inc else q), True


def round_fraction_to_fp(fmt: tuple[int, int], val: Fraction, zero_sign: int, rm: int) -> tuple[int, int]:
    if val == 0:
        return pack_zero(fmt, zero_sign), 0
    sign = 1 if val < 0 else 0
    aval = -val if sign else val
    e, s = fmt
    f = s - 1
    bias = (1 << (e - 1)) - 1
    emin = 1 - bias
    emax = bias
    exp_u = _floor_log2_pos(aval)

    # Unbounded-exponent rounding to detect tininess after rounding (RISC-V rule)
    shift_u = (s - 1) - exp_u
    scaled_u = aval * (1 << shift_u) if shift_u >= 0 else aval / (1 << (-shift_u))
    q_u, _ = _round_unsigned_ratio(scaled_u, sign, rm)
    exp_u_round = exp_u
    if q_u == (1 << s):
        q_u >>= 1
        exp_u_round += 1
    tiny = exp_u_round < emin

    # Actual destination format rounding (normal vs subnormal)
    if exp_u >= emin:
        q, inexact = _round_unsigned_ratio(scaled_u, sign, rm)
        exp_out = exp_u
        if q == (1 << s):
            q >>= 1
            exp_out += 1
        if exp_out > emax:
            ovf_inf = (rm in (0, 4)) or (rm == 2 and sign == 1) or (rm == 3 and sign == 0)
            return (pack_inf(fmt, sign) if ovf_inf else pack_max_finite(fmt, sign)), (FLAG_OF | FLAG_NX)
        bits = (sign << (e + f)) | ((exp_out + bias) << f) | (q & ((1 << f) - 1))
        flags = (FLAG_UF if (tiny and inexact) else 0) | (FLAG_NX if inexact else 0)
        return bits, flags

    # Subnormal range: quantum is 2^(emin - f)
    shift_sub = f - emin
    scaled_sub = aval * (1 << shift_sub)
    q_sub, inexact = _round_unsigned_ratio(scaled_sub, sign, rm)
    if q_sub == 0:
        return pack_zero(fmt, sign), (FLAG_UF | FLAG_NX)
    if q_sub == (1 << f):
        bits = (sign << (e + f)) | (1 << f)
    else:
        bits = (sign << (e + f)) | q_sub
    flags = (FLAG_UF if (tiny and inexact) else 0) | (FLAG_NX if inexact else 0)
    return bits, flags


def fp_fma(fmt: tuple[int, int], a: int, b: int, c: int, rm: int, neg_prod: bool = False, neg_c: bool = False) -> tuple[int, int]:
    ka, sa, va = unpack_fp(fmt, a)
    kb, sb, vb = unpack_fp(fmt, b)
    kc, sc, vc = unpack_fp(fmt, c)
    ps = sa ^ sb ^ (1 if neg_prod else 0)
    cs = sc ^ (1 if neg_c else 0)
    snan = ka == "snan" or kb == "snan" or kc == "snan"
    any_nan = ka in ("snan", "qnan") or kb in ("snan", "qnan") or kc in ("snan", "qnan")
    inf_zero = (ka == "inf" and kb == "zero") or (ka == "zero" and kb == "inf")
    if any_nan or inf_zero:
        return canon_nan(fmt), (FLAG_NV if (snan or inf_zero) else 0)
    inf_prod = ka == "inf" or kb == "inf"
    if inf_prod and kc == "inf":
        if ps != cs:
            return canon_nan(fmt), FLAG_NV
        return pack_inf(fmt, ps), 0
    if inf_prod:
        return pack_inf(fmt, ps), 0
    if kc == "inf":
        return pack_inf(fmt, cs), 0
    p_val = va * vb
    if neg_prod:
        p_val = -p_val
    c_val = -vc if neg_c else vc
    total = p_val + c_val
    if total == 0:
        if ka == "zero" or kb == "zero":
            if kc == "zero":
                zsign = ps if ps == cs else (1 if rm == 2 else 0)
            else:
                zsign = cs
        else:
            zsign = 1 if rm == 2 else 0
        return pack_zero(fmt, zsign), 0
    return round_fraction_to_fp(fmt, total, 0, rm)


def fp_add(fmt, a, b, rm, sub=False):
    e, s = fmt
    one = ((1 << (e - 1)) - 1) << (s - 1)
    return fp_fma(fmt, a, one, b, rm, neg_prod=False, neg_c=sub)


def fp_mul(fmt, a, b, rm):
    ka, sa, va = unpack_fp(fmt, a)
    kb, sb, vb = unpack_fp(fmt, b)
    ps = sa ^ sb
    snan = ka == "snan" or kb == "snan"
    if ka in ("snan", "qnan") or kb in ("snan", "qnan"):
        return canon_nan(fmt), (FLAG_NV if snan else 0)
    if (ka == "inf" and kb == "zero") or (ka == "zero" and kb == "inf"):
        return canon_nan(fmt), FLAG_NV
    if ka == "inf" or kb == "inf":
        return pack_inf(fmt, ps), 0
    if ka == "zero" or kb == "zero":
        return pack_zero(fmt, ps), 0
    return round_fraction_to_fp(fmt, va * vb, ps, rm)


def fp_div(fmt, a, b, rm):
    ka, sa, va = unpack_fp(fmt, a)
    kb, sb, vb = unpack_fp(fmt, b)
    qs = sa ^ sb
    snan = ka == "snan" or kb == "snan"
    if ka in ("snan", "qnan") or kb in ("snan", "qnan"):
        return canon_nan(fmt), (FLAG_NV if snan else 0)
    if (ka == "zero" and kb == "zero") or (ka == "inf" and kb == "inf"):
        return canon_nan(fmt), FLAG_NV
    if kb == "zero":
        return pack_inf(fmt, qs), FLAG_DZ
    if ka == "inf":
        return pack_inf(fmt, qs), 0
    if ka == "zero" or kb == "inf":
        return pack_zero(fmt, qs), 0
    return round_fraction_to_fp(fmt, va / vb, qs, rm)


def fp_sqrt(fmt, a, rm):
    ka, sa, va = unpack_fp(fmt, a)
    if ka in ("snan", "qnan"):
        return canon_nan(fmt), (FLAG_NV if ka == "snan" else 0)
    if ka == "zero":
        return pack_zero(fmt, sa), 0
    if sa == 1:
        return canon_nan(fmt), FLAG_NV
    if ka == "inf":
        return pack_inf(fmt, 0), 0
    # Exact rounded square root via integer sqrt with extra precision bits
    e, s = fmt
    f = s - 1
    bias = (1 << (e - 1)) - 1
    exp_a = _floor_log2_pos(va)
    exp_r = exp_a // 2
    # Scale va by 2^(2 * shift) so sqrt(va) * 2^shift has at least s + 4 bits
    shift = (s + 4) - exp_r
    scaled = va * (1 << (2 * shift)) if shift >= 0 else va / (1 << (-2 * shift))
    # Represent sqrt(scaled) as rational with exact sticky via floor(sqrt(p/q))
    # Since va is a dyadic rational, scaled is an integer for shift large enough
    p = scaled.numerator
    q = scaled.denominator
    assert q == 1, f"Expected dyadic integer after scaling, got q={q}"
    r = math.isqrt(p)
    exact = (r * r == p)
    # Build exact rational representation preserving exact/inexact sticky for rounding
    if exact:
        approx = Fraction(r, 1 << shift) if shift >= 0 else Fraction(r << (-shift), 1)
    else:
        # r < sqrt(p) < r + 1 => add 1/2 ulp at bit -(shift+1) strictly between r and r+1
        approx = Fraction(2 * r + 1, 1 << (shift + 1)) if shift >= 0 else Fraction((2 * r + 1) << (-shift - 1), 1)
    return round_fraction_to_fp(fmt, approx, 0, rm)


def fp_convert(src_fmt, dst_fmt, bits, rm):
    k, s, v = unpack_fp(src_fmt, bits)
    if k in ("snan", "qnan"):
        return canon_nan(dst_fmt), (FLAG_NV if k == "snan" else 0)
    if k == "inf":
        return pack_inf(dst_fmt, s), 0
    if k == "zero":
        return pack_zero(dst_fmt, s), 0
    return round_fraction_to_fp(dst_fmt, v, s, rm)


def fp_to_int(src_fmt, bits, int_bits: int, signed: bool, rm: int) -> tuple[int, int]:
    k, s, v = unpack_fp(src_fmt, bits)
    max_val = (1 << (int_bits - 1)) - 1 if signed else (1 << int_bits) - 1
    min_val = -(1 << (int_bits - 1)) if signed else 0
    mask = (1 << int_bits) - 1
    if k in ("snan", "qnan"):
        return max_val & mask, FLAG_NV
    if k == "inf":
        return (min_val if s else max_val) & mask, FLAG_NV
    if k == "zero":
        return 0, 0
    aval = -v if s else v
    q, inexact = _round_unsigned_ratio(aval, s, rm)
    ival = -q if s else q
    if ival > max_val:
        return max_val & mask, FLAG_NV
    if ival < min_val:
        return min_val & mask, FLAG_NV
    return ival & mask, (FLAG_NX if inexact else 0)


def int_to_fp(dst_fmt, raw: int, int_bits: int, signed: bool, rm: int) -> tuple[int, int]:
    mask = (1 << int_bits) - 1
    val = raw & mask
    if signed and (val & (1 << (int_bits - 1))):
        val -= 1 << int_bits
    return round_fraction_to_fp(dst_fmt, Fraction(val, 1), 0, rm)


def fp_minmax(fmt, a, b, is_max: bool, is_num: bool = False) -> tuple[int, int]:
    ka, sa, va = unpack_fp(fmt, a)
    kb, sb, vb = unpack_fp(fmt, b)
    snan = ka == "snan" or kb == "snan"
    nan_a = ka in ("snan", "qnan")
    nan_b = kb in ("snan", "qnan")
    flags = FLAG_NV if snan else 0
    if nan_a or nan_b:
        if is_num or (nan_a and nan_b):
            return canon_nan(fmt), flags
        return (b if nan_a else a), flags
    if ka == "zero" and kb == "zero":
        sign = (sa & sb) if is_max else (sa | sb)
        return pack_zero(fmt, sign), 0
    def order(k, s, v):
        if k == "inf":
            return (-1 if s else 1, Fraction(0))
        return (0, v)
    oa, ob = order(ka, sa, va), order(kb, sb, vb)
    if is_max:
        return (a if oa > ob else b), 0
    return (a if oa < ob else b), 0


def fp_cmp(fmt, a, b, mode: str) -> tuple[int, int]:
    ka, sa, va = unpack_fp(fmt, a)
    kb, sb, vb = unpack_fp(fmt, b)
    snan = ka == "snan" or kb == "snan"
    nan = ka in ("snan", "qnan") or kb in ("snan", "qnan")
    signaling = mode in ("lt", "le", "gt", "ge")
    flags = FLAG_NV if (snan or (signaling and nan)) else 0
    if nan:
        return (1 if mode == "ne" else 0), flags
    def order(k, s, v):
        if k == "inf":
            return (-1 if s else 1, Fraction(0))
        return (0, v)
    oa, ob = order(ka, sa, va), order(kb, sb, vb)
    if mode == "eq":
        return (1 if oa == ob else 0), flags
    if mode == "ne":
        return (1 if oa != ob else 0), flags
    if mode in ("lt", "ltq"):
        return (1 if oa < ob else 0), flags
    if mode in ("le", "leq"):
        return (1 if oa <= ob else 0), flags
    if mode == "gt":
        return (1 if oa > ob else 0), flags
    if mode == "ge":
        return (1 if oa >= ob else 0), flags
    raise ValueError(mode)


def fp_class(fmt, a: int) -> int:
    e, s = fmt
    f = s - 1
    sign = (a >> (e + f)) & 1
    exp = (a >> f) & ((1 << e) - 1)
    frac = a & ((1 << f) - 1)
    if exp == (1 << e) - 1:
        if frac == 0:
            return (1 << 0) if sign else (1 << 7)
        return (1 << 9) if ((frac >> (f - 1)) & 1) else (1 << 8)
    if exp == 0:
        if frac == 0:
            return (1 << 3) if sign else (1 << 4)
        return (1 << 2) if sign else (1 << 5)
    return (1 << 1) if sign else (1 << 6)


def fp_sgnj(fmt, a: int, b: int, mode: str) -> int:
    e, s = fmt
    w = e + s
    mag = a & ((1 << (w - 1)) - 1)
    sa = (a >> (w - 1)) & 1
    sb = (b >> (w - 1)) & 1
    sout = sb if mode == "sgnj" else (sb ^ 1) if mode == "sgnjn" else (sa ^ sb)
    return (sout << (w - 1)) | mag


def fp_est7(fmt, a: int, rm: int, is_rec7: bool) -> tuple[int, int]:
    e, s = fmt
    f = s - 1
    bias = (1 << (e - 1)) - 1
    sign = (a >> (e + f)) & 1
    exp = (a >> f) & ((1 << e) - 1)
    frac = a & ((1 << f) - 1)
    is_nan = exp == (1 << e) - 1 and frac != 0
    is_snan = is_nan and ((frac >> (f - 1)) & 1) == 0
    is_inf = exp == (1 << e) - 1 and frac == 0
    is_zero = exp == 0 and frac == 0
    is_sub = exp == 0 and frac != 0
    if not is_rec7:
        if is_nan:
            return canon_nan(fmt), (FLAG_NV if is_snan else 0)
        if is_zero:
            return pack_inf(fmt, sign), FLAG_DZ
        if sign:
            return canon_nan(fmt), FLAG_NV
        if is_inf:
            return 0, 0
        if is_sub:
            lz = f - frac.bit_length()
            norm_exp = -lz
            norm_frac = ((frac << (lz + 1)) & ((1 << f) - 1))
        else:
            norm_exp = exp
            norm_frac = frac
        idx = ((norm_exp & 1) << 6) | (norm_frac >> (f - 6))
        sig_out = RSQRT7_TABLE[idx]
        exp_out = (3 * bias - 1 - norm_exp) >> 1
        return (exp_out << f) | (sig_out << (f - 7)), 0
    if is_nan:
        return canon_nan(fmt), (FLAG_NV if is_snan else 0)
    if is_zero:
        return pack_inf(fmt, sign), FLAG_DZ
    if is_inf:
        return pack_zero(fmt, sign), 0
    if is_sub:
        lz = f - frac.bit_length()
        norm_exp = -lz
        norm_frac = ((frac << (lz + 1)) & ((1 << f) - 1))
    else:
        norm_exp = exp
        norm_frac = frac
    if norm_exp < -1:
        ovf_inf = (rm in (0, 4)) or (rm == 2 and sign == 1) or (rm == 3 and sign == 0)
        return (pack_inf(fmt, sign) if ovf_inf else pack_max_finite(fmt, sign)), (FLAG_OF | FLAG_NX)
    idx = norm_frac >> (f - 7)
    sig_out = REC7_TABLE[idx]
    rec_exp = 2 * bias - 1 - norm_exp
    if rec_exp == 0:
        return (sign << (e + f)) | (1 << (f - 1)) | (sig_out << (f - 8)), 0
    if rec_exp == -1:
        return (sign << (e + f)) | (1 << (f - 2)) | (sig_out << (f - 9)), 0
    return (sign << (e + f)) | (rec_exp << f) | (sig_out << (f - 7)), 0


def clmul_ref(a: int, b: int) -> tuple[int, int, int]:
    prod = 0
    for i in range(64):
        if (b >> i) & 1:
            prod ^= a << i
    low = prod & ((1 << 64) - 1)
    rev = (prod >> 63) & ((1 << 64) - 1)
    high = (prod >> 64) & ((1 << 64) - 1)
    return low, rev, high


def box16_64(v: int) -> int:
    return 0xFFFFFFFFFFFF0000 | (v & 0xFFFF)


def box32_64(v: int) -> int:
    return 0xFFFFFFFF00000000 | (v & 0xFFFFFFFF)


def unbox16_64(v: int, is_bf16: bool = False) -> int:
    if (v >> 16) != 0xFFFFFFFFFFFF:
        return 0x7FC0 if is_bf16 else 0x7E00
    return v & 0xFFFF


def unbox32_64(v: int) -> int:
    if (v >> 32) != 0xFFFFFFFF:
        return 0x7FC00000
    return v & 0xFFFFFFFF


# ---------------------------------------------------------------------------
# Vector & scalar instruction encoders
# ---------------------------------------------------------------------------

def enc_r(funct7, rs2, rs1, funct3, rd, opcode):
    return ((funct7 & 0x7F) << 25) | ((rs2 & 0x1F) << 20) | ((rs1 & 0x1F) << 15) | ((funct3 & 0x7) << 12) | ((rd & 0x1F) << 7) | (opcode & 0x7F)


def enc_r4(rs3, fmt, rs2, rs1, rm, rd, opcode):
    return ((rs3 & 0x1F) << 27) | ((fmt & 0x3) << 25) | ((rs2 & 0x1F) << 20) | ((rs1 & 0x1F) << 15) | ((rm & 0x7) << 12) | ((rd & 0x1F) << 7) | (opcode & 0x7F)


def enc_i(imm, rs1, funct3, rd, opcode):
    return ((imm & 0xFFF) << 20) | ((rs1 & 0x1F) << 15) | ((funct3 & 0x7) << 12) | ((rd & 0x1F) << 7) | (opcode & 0x7F)


def enc_s(imm, rs2, rs1, funct3, opcode):
    imm &= 0xFFF
    return (((imm >> 5) & 0x7F) << 25) | ((rs2 & 0x1F) << 20) | ((rs1 & 0x1F) << 15) | ((funct3 & 0x7) << 12) | ((imm & 0x1F) << 7) | (opcode & 0x7F)


def enc_u(imm20, rd, opcode):
    return ((imm20 & 0xFFFFF) << 12) | ((rd & 0x1F) << 7) | (opcode & 0x7F)


def enc_v(funct6, vm, vs2, vs1, funct3, vd):
    return ((funct6 & 0x3F) << 26) | ((vm & 1) << 25) | ((vs2 & 0x1F) << 20) | ((vs1 & 0x1F) << 15) | ((funct3 & 0x7) << 12) | ((vd & 0x1F) << 7) | 0x57


def enc_vsetivli(rd, uimm, vtypei):
    return (0x3 << 30) | ((vtypei & 0x3FF) << 20) | ((uimm & 0x1F) << 15) | (0x7 << 12) | ((rd & 0x1F) << 7) | 0x57


def enc_vle(vd, rs1, eew_f3, vm=1):
    return (vm << 25) | ((rs1 & 0x1F) << 15) | ((eew_f3 & 0x7) << 12) | ((vd & 0x1F) << 7) | 0x07


def enc_vse(vs3, rs1, eew_f3, vm=1):
    return (vm << 25) | ((rs1 & 0x1F) << 15) | ((eew_f3 & 0x7) << 12) | ((vs3 & 0x1F) << 7) | 0x27


# ---------------------------------------------------------------------------
# Test vector generation for Scalar FPU, Vector FPU, and Full Core E2E
# ---------------------------------------------------------------------------

FP16_CORNERS = [
    0x0000, 0x8000, 0x0001, 0x8001, 0x03FF, 0x83FF, 0x0400, 0x8400,
    0x3555, 0x3800, 0x3C00, 0xBC00, 0x3E00, 0x4000, 0xC000, 0x4200,
    0x4400, 0x5640, 0x7BFF, 0xFBFF, 0x7C00, 0xFC00, 0x7E00, 0xFE01, 0x7D00, 0xFD01,
]

BF16_CORNERS = [
    0x0000, 0x8000, 0x0001, 0x8001, 0x007F, 0x807F, 0x0080, 0x8080,
    0x3F00, 0x3F80, 0xBF80, 0x4000, 0xC000, 0x4049, 0x7F7F, 0xFF7F,
    0x7F80, 0xFF80, 0x7FC0, 0xFFC1, 0x7F81, 0xFF81,
]

FP32_BF16_BOUNDARIES = [
    0x00000000, 0x80000000, 0x00000001, 0x80000001,
    0x00007FFF, 0x00008000, 0x00008001, 0x00010000, 0x00018000,
    0x007F0001, 0x007F7FFF, 0x007F8000, 0x007F8001, 0x007FBFFF, 0x007FC000, 0x007FFFFF,
    0x807F0001, 0x807F8000, 0x807FC000, 0x807FFFFF,
    0x00800000, 0x3F800000, 0x3F808000, 0x3F818000, 0xBF808001,
    0x7F7F7FFF, 0x7F7F8000, 0x7F7F8001, 0x7F7FFFFF,
    0xFF7F7FFF, 0xFF7F8000, 0xFF7FFFFF,
    0x7F800000, 0xFF800000, 0x7FC00000, 0xFFC00001, 0x7F800001, 0xFF800001,
]


def build_scalar_fpu_vectors() -> list[tuple[int, int, int, int, int, int, int, str]]:
    """Return (insn, a, b, c, rm, exp_val, exp_flags, tag) for DitDahA1Fpu."""
    rng = random.Random(0x2026A101)
    vecs = []

    def add_vec(insn, a, b, c, rm, exp_val, exp_flags, tag):
        vecs.append((insn, a, b, c, rm, exp_val, exp_flags, tag))

    # 1. Zfbfmin: fcvt.s.bf16 (0x40600053) and fcvt.bf16.s (0x44800053)
    for bf in BF16_CORNERS:
        for rm in range(5):
            # Properly NaN-boxed
            res32, fl = fp_convert(FMT_BF16, FMT_FP32, bf, rm)
            add_vec(enc_r(0x20, 6, 1, rm, 2, 0x53), box16_64(bf), 0, 0, rm, box32_64(res32), fl, f"fcvt.s.bf16.{rm}")
        # Improperly boxed input -> canonical qNaN, NV=0
        add_vec(enc_r(0x20, 6, 1, 0, 2, 0x53), bf, 0, 0, 0, box32_64(0x7FC00000), 0, "fcvt.s.bf16.unboxed")

    for f32 in FP32_BF16_BOUNDARIES + [rng.getrandbits(32) for _ in range(40)]:
        for rm in range(5):
            res16, fl = fp_convert(FMT_FP32, FMT_BF16, f32, rm)
            add_vec(enc_r(0x22, 8, 1, rm, 2, 0x53), box32_64(f32), 0, 0, rm, box16_64(res16), fl, f"fcvt.bf16.s.{rm}")
    # Improperly boxed FP32 -> canonical BF16 qNaN, NV=0
    add_vec(enc_r(0x22, 8, 1, 0, 2, 0x53), 0x000000003F800000, 0, 0, 0, box16_64(0x7FC0), 0, "fcvt.bf16.s.unboxed")

    # 2. Zfh arithmetic, FMA, div, sqrt across all 5 rounding modes
    h_pairs = [(a, b) for a in FP16_CORNERS[:14] for b in FP16_CORNERS[10:]]
    h_pairs += [(rng.getrandbits(16), rng.getrandbits(16)) for _ in range(60)]
    for idx, (ha, hb) in enumerate(h_pairs):
        rm = idx % 5
        # fadd.h / fsub.h / fmul.h / fdiv.h
        for fn, fn_name, func in [
            (0x02, "fadd.h", lambda x, y, r: fp_add(FMT_FP16, x, y, r, False)),
            (0x06, "fsub.h", lambda x, y, r: fp_add(FMT_FP16, x, y, r, True)),
            (0x0A, "fmul.h", lambda x, y, r: fp_mul(FMT_FP16, x, y, r)),
            (0x0E, "fdiv.h", lambda x, y, r: fp_div(FMT_FP16, x, y, r)),
        ]:
            rv, fl = func(ha, hb, rm)
            add_vec(enc_r(fn, 2, 1, rm, 3, 0x53), box16_64(ha), box16_64(hb), 0, rm, box16_64(rv), fl, f"{fn_name}.{rm}")

    # Test improper NaN-boxing on fadd.h
    add_vec(enc_r(0x02, 2, 1, 0, 3, 0x53), 0x1234000000003C00, box16_64(0x3C00), 0, 0, box16_64(0x7E00), 0, "fadd.h.unboxed")

    # fsqrt.h across all corners & rounding modes
    for ha in FP16_CORNERS + [rng.getrandbits(16) for _ in range(25)]:
        for rm in range(5):
            rv, fl = fp_sqrt(FMT_FP16, ha, rm)
            add_vec(enc_r(0x2E, 0, 1, rm, 3, 0x53), box16_64(ha), 0, 0, rm, box16_64(rv), fl, f"fsqrt.h.{rm}")

    # FMA (fmadd.h, fmsub.h, fnmsub.h, fnmadd.h)
    fma_triples = [
        (0x3C00, 0x4000, 0x4200), (0x7BFF, 0x3C00, 0x8001), (0x0001, 0x0001, 0x0001),
        (0x3C00, 0xBC00, 0x3C00), (0x7C00, 0x0000, 0x3C00), (0x7C00, 0x3C00, 0xFC00),
        (0x7D00, 0x3C00, 0x3C00), (0x03FF, 0x03FF, 0x83FF),
    ] + [(rng.getrandbits(16), rng.getrandbits(16), rng.getrandbits(16)) for _ in range(40)]
    for idx, (ha, hb, hc) in enumerate(fma_triples):
        rm = idx % 5
        for op, np_, nc_, nm in [
            (0x43, False, False, "fmadd.h"),
            (0x47, False, True, "fmsub.h"),
            (0x4B, True, False, "fnmsub.h"),
            (0x4F, True, True, "fnmadd.h"),
        ]:
            rv, fl = fp_fma(FMT_FP16, ha, hb, hc, rm, neg_prod=np_, neg_c=nc_)
            add_vec(enc_r4(3, 2, 2, 1, rm, 4, op), box16_64(ha), box16_64(hb), box16_64(hc), rm, box16_64(rv), fl, f"{nm}.{rm}")

    # sgnj, min/max/minm/maxm, eq/lt/le/leq/ltq, class
    for ha in FP16_CORNERS[:16]:
        add_vec(enc_r(0x72, 0, 1, 1, 3, 0x53), box16_64(ha), 0, 0, 0, fp_class(FMT_FP16, ha), 0, "fclass.h")
        for hb in FP16_CORNERS[12:]:
            for f3, mode in [(0, "sgnj"), (1, "sgnjn"), (2, "sgnjx")]:
                add_vec(enc_r(0x12, 2, 1, f3, 3, 0x53), box16_64(ha), box16_64(hb), 0, 0, box16_64(fp_sgnj(FMT_FP16, ha, hb, mode)), 0, f"f{mode}.h")
            for f3, is_max, is_num in [(0, False, False), (1, True, False), (2, False, True), (3, True, True)]:
                rv, fl = fp_minmax(FMT_FP16, ha, hb, is_max, is_num)
                add_vec(enc_r(0x16, 2, 1, f3, 3, 0x53), box16_64(ha), box16_64(hb), 0, 0, box16_64(rv), fl, f"fminmax.{f3}.h")
            for f3, cm in [(2, "eq"), (1, "lt"), (0, "le"), (4, "leq"), (5, "ltq")]:
                rv, fl = fp_cmp(FMT_FP16, ha, hb, cm)
                add_vec(enc_r(0x52, 2, 1, f3, 3, 0x53), box16_64(ha), box16_64(hb), 0, 0, rv, fl, f"f{cm}.h")

    # fcvt.{w,wu,l,lu}.h and fcvt.h.{w,wu,l,lu}
    for ha in FP16_CORNERS:
        for rm in range(5):
            for rs2, ibits, sgn, nm in [(0, 32, True, "w"), (1, 32, False, "wu"), (2, 64, True, "l"), (3, 64, False, "lu")]:
                rv, fl = fp_to_int(FMT_FP16, ha, ibits, sgn, rm)
                if ibits == 32 and (rv & 0x80000000):
                    rv |= 0xFFFFFFFF00000000
                add_vec(enc_r(0x62, rs2, 1, rm, 3, 0x53), box16_64(ha), 0, 0, rm, rv, fl, f"fcvt.{nm}.h.{rm}")
    int_samples = [0, 1, -1, 7, -7, 2048, 2049, 65504, 65520, -65520, 0x7FFFFFFF, -0x80000000, 0xFFFFFFFF, 0x7FFFFFFFFFFFFFFF, -0x8000000000000000]
    for raw in int_samples:
        u64 = raw & 0xFFFFFFFFFFFFFFFF
        for rm in range(5):
            for rs2, ibits, sgn, nm in [(0, 32, True, "w"), (1, 32, False, "wu"), (2, 64, True, "l"), (3, 64, False, "lu")]:
                rv, fl = int_to_fp(FMT_FP16, u64, ibits, sgn, rm)
                add_vec(enc_r(0x6A, rs2, 1, rm, 3, 0x53), u64, 0, 0, rm, box16_64(rv), fl, f"fcvt.h.{nm}.{rm}")

    # 5. Zfa + Zfh: fli.h (all 32 indices), fround.h, froundnx.h across all 5 rounding modes
    fli_h_table = [
        0xBC00, 0x0400, 0x0100, 0x0200, 0x1C00, 0x2000, 0x2C00, 0x3000,
        0x3400, 0x3500, 0x3600, 0x3700, 0x3800, 0x3900, 0x3A00, 0x3B00,
        0x3C00, 0x3D00, 0x3E00, 0x3F00, 0x4000, 0x4100, 0x4200, 0x4400,
        0x4800, 0x4C00, 0x5800, 0x5C00, 0x7800, 0x7C00, 0x7C00, 0x7E00,
    ]
    for rs1_idx, exp_h in enumerate(fli_h_table):
        add_vec(enc_r(0x7A, 1, rs1_idx, 0, 3, 0x53), 0, 0, 0, 0, box16_64(exp_h), 0, f"fli.h.{rs1_idx}")

    for ha in FP16_CORNERS:
        for rm in range(5):
            ka, sa, va = unpack_fp(FMT_FP16, ha)
            if ka in ("qnan", "snan"):
                exp_r = canon_nan(FMT_FP16)
                fl_r = FLAG_NV if ka == "snan" else 0
                fl_rnx = fl_r
            elif ka in ("inf", "zero"):
                exp_r, fl_r, fl_rnx = ha, 0, 0
            else:
                if va.denominator == 1:
                    exp_r, fl_r, fl_rnx = ha, 0, 0
                else:
                    q_abs, _ = _round_unsigned_ratio(-va if sa else va, sa, rm)
                    if q_abs == 0:
                        exp_r = pack_zero(FMT_FP16, sa)
                    else:
                        exp_r, _ = round_fraction_to_fp(FMT_FP16, Fraction(-q_abs if sa else q_abs), sa, rm)
                    fl_r, fl_rnx = 0, FLAG_NX
            add_vec(enc_r(0x22, 4, 1, rm, 3, 0x53), box16_64(ha), 0, 0, rm, box16_64(exp_r), fl_r, f"fround.h.{rm}")
            add_vec(enc_r(0x22, 5, 1, rm, 3, 0x53), box16_64(ha), 0, 0, rm, box16_64(exp_r), fl_rnx, f"froundnx.h.{rm}")

    return vecs


def build_vector_fpu_vectors():
    """Return test tuples for DitDahA1VectorFpu & timing-invariance checks."""
    rng = random.Random(0x2026A102)
    vecs = []

    def pack16(elems):
        v = 0
        for i, e in enumerate(elems):
            v |= (e & 0xFFFF) << (16 * i)
        return v

    def pack32(elems):
        v = 0
        for i, e in enumerate(elems):
            v |= (e & 0xFFFFFFFF) << (32 * i)
        return v

    def pack8(elems):
        v = 0
        for i, e in enumerate(elems):
            v |= (e & 0xFF) << (8 * i)
        return v

    def add_v(op, sew, frm, wid, nar, masked, vs1, vs2, vs2hi, vd, mask, elem_act, bmask, bmaskhi, exp_lo, exp_hi, exp_mres, exp_fl, exp_lat, tag):
        vecs.append((op, sew, frm, wid, nar, masked, vs1, vs2, vs2hi, vd, mask, elem_act, bmask, bmaskhi, exp_lo, exp_hi, exp_mres, exp_fl, exp_lat, tag))

    # 1. Single-width FP16 streaming FMA/add/sub/rsub/mul (expected latency = 7)
    for idx in range(30):
        frm = idx % 5
        a = [FP16_CORNERS[(idx * 3 + k) % len(FP16_CORNERS)] if idx < 10 else rng.getrandbits(16) for k in range(4)]
        b = [FP16_CORNERS[(idx * 5 + k + 7) % len(FP16_CORNERS)] if idx < 10 else rng.getrandbits(16) for k in range(4)]
        d = [FP16_CORNERS[(idx * 7 + k + 13) % len(FP16_CORNERS)] if idx < 10 else rng.getrandbits(16) for k in range(4)]
        act = 0xF if idx % 3 else (1 + (idx % 14))
        for op, fn in [
            (0, lambda x1, x2, xd, r: fp_add(FMT_FP16, x2, x1, r, False)),
            (1, lambda x1, x2, xd, r: fp_add(FMT_FP16, x2, x1, r, True)),
            (2, lambda x1, x2, xd, r: fp_add(FMT_FP16, x1, x2, r, True)),
            (3, lambda x1, x2, xd, r: fp_mul(FMT_FP16, x2, x1, r)),
            (9, lambda x1, x2, xd, r: fp_fma(FMT_FP16, x1, x2, xd, r, False, False)),
            (10, lambda x1, x2, xd, r: fp_fma(FMT_FP16, x1, x2, xd, r, True, True)),
            (11, lambda x1, x2, xd, r: fp_fma(FMT_FP16, x1, x2, xd, r, False, True)),
            (12, lambda x1, x2, xd, r: fp_fma(FMT_FP16, x1, x2, xd, r, True, False)),
            (13, lambda x1, x2, xd, r: fp_fma(FMT_FP16, x1, xd, x2, r, False, False)),
            (14, lambda x1, x2, xd, r: fp_fma(FMT_FP16, x1, xd, x2, r, True, True)),
            (15, lambda x1, x2, xd, r: fp_fma(FMT_FP16, x1, xd, x2, r, False, True)),
            (16, lambda x1, x2, xd, r: fp_fma(FMT_FP16, x1, xd, x2, r, True, False)),
        ]:
            res = []
            fl = 0
            for k in range(4):
                rk, fk = fn(a[k], b[k], d[k], frm)
                res.append(rk)
                if (act >> k) & 1:
                    fl |= fk
            add_v(op, 1, frm, 0, 0, 0, pack16(a), pack16(b), 0, pack16(d), 0xF, act, 0xFF, 0, pack16(res), 0, 0, fl, 7, f"fp16_fma_{op}")

    # 2. FP16 div, rdiv, sqrt (Zvkt exact latency = 13 across all inputs!)
    for idx in range(15):
        frm = idx % 5
        a = [FP16_CORNERS[(idx * 2 + k) % len(FP16_CORNERS)] if idx < 8 else rng.getrandbits(16) for k in range(4)]
        b = [FP16_CORNERS[(idx * 3 + k + 5) % len(FP16_CORNERS)] if idx < 8 else rng.getrandbits(16) for k in range(4)]
        for op, fn in [
            (4, lambda x1, x2, r: fp_div(FMT_FP16, x2, x1, r)),
            (5, lambda x1, x2, r: fp_div(FMT_FP16, x1, x2, r)),
            (6, lambda x1, x2, r: fp_sqrt(FMT_FP16, x2, r)),
        ]:
            res, fl = [], 0
            for k in range(4):
                rk, fk = fn(a[k], b[k], frm)
                res.append(rk)
                fl |= fk
            add_v(op, 1, frm, 0, 0, 0, pack16(a), pack16(b), 0, 0, 0xF, 0xF, 0xFF, 0, pack16(res), 0, 0, fl, 13, f"fp16_div_{op}")

    # 3. FP16 est7, min/max, sgnj, class, cmp, merge
    for idx in range(12):
        frm = idx % 5
        a = [FP16_CORNERS[(idx + k) % len(FP16_CORNERS)] for k in range(4)]
        b = [FP16_CORNERS[(idx * 2 + k + 3) % len(FP16_CORNERS)] for k in range(4)]
        for op, is_rec in [(7, False), (8, True)]:
            res, fl = [], 0
            for k in range(4):
                rk, fk = fp_est7(FMT_FP16, b[k], frm, is_rec)
                res.append(rk)
                fl |= fk
            add_v(op, 1, frm, 0, 0, 0, 0, pack16(b), 0, 0, 0xF, 0xF, 0xFF, 0, pack16(res), 0, 0, fl, 4, f"fp16_est_{op}")
        for op, is_max in [(19, False), (20, True)]:
            res, fl = [], 0
            for k in range(4):
                rk, fk = fp_minmax(FMT_FP16, b[k], a[k], is_max)
                res.append(rk)
                fl |= fk
            add_v(op, 1, frm, 0, 0, 0, pack16(a), pack16(b), 0, 0, 0xF, 0xF, 0xFF, 0, pack16(res), 0, 0, fl, 4, f"fp16_mm_{op}")
        for op, mode in [(21, "sgnj"), (22, "sgnjn"), (23, "sgnjx")]:
            res = [fp_sgnj(FMT_FP16, b[k], a[k], mode) for k in range(4)]
            add_v(op, 1, frm, 0, 0, 0, pack16(a), pack16(b), 0, 0, 0xF, 0xF, 0xFF, 0, pack16(res), 0, 0, 0, 3, f"fp16_{mode}")
        cls = [fp_class(FMT_FP16, b[k]) for k in range(4)]
        add_v(24, 1, frm, 0, 0, 0, 0, pack16(b), 0, 0, 0xF, 0xF, 0xFF, 0, pack16(cls), 0, 0, 0, 3, "fp16_class")
        for op, cm in [(25, "eq"), (26, "ne"), (27, "lt"), (28, "le"), (29, "gt"), (30, "ge")]:
            mres, fl = 0, 0
            for k in range(4):
                rk, fk = fp_cmp(FMT_FP16, b[k], a[k], cm)
                mres |= rk << k
                fl |= fk
            add_v(op, 1, frm, 0, 0, 0, pack16(a), pack16(b), 0, 0, 0xF, 0xF, 0xFF, 0, 0, 0, mres, fl, 4, f"fp16_cmp_{cm}")
        m = idx & 0xF
        mrg = [a[k] if ((m >> k) & 1) else b[k] for k in range(4)]
        add_v(39, 1, frm, 0, 0, 1, pack16(a), pack16(b), 0, 0, m, 0xF, 0xFF, 0, pack16(mrg), 0, 0, 0, 3, "fp16_merge")

    # 4. Widening FP16 -> FP32 (vfwadd, vfwsub, vfwadd.w, vfwsub.w, vfwmul, vfwmacc*, exact latency = 10)
    for idx in range(15):
        frm = idx % 5
        a16 = [FP16_CORNERS[(idx * 3 + k) % len(FP16_CORNERS)] if idx < 8 else rng.getrandbits(16) for k in range(4)]
        b16 = [FP16_CORNERS[(idx * 5 + k + 2) % len(FP16_CORNERS)] if idx < 8 else rng.getrandbits(16) for k in range(4)]
        d32 = [FP32_BF16_BOUNDARIES[(idx * 2 + k) % len(FP32_BF16_BOUNDARIES)] if idx < 8 else rng.getrandbits(32) for k in range(4)]
        a32 = [fp_convert(FMT_FP16, FMT_FP32, x, frm) for x in a16]
        b32 = [fp_convert(FMT_FP16, FMT_FP32, x, frm) for x in b16]
        for op, wide_vs2, fn in [
            (0, False, lambda k: (fp_add(FMT_FP32, b32[k][0], a32[k][0], frm, False), a32[k][1] | b32[k][1])),
            (1, False, lambda k: (fp_add(FMT_FP32, b32[k][0], a32[k][0], frm, True), a32[k][1] | b32[k][1])),
            (17, True, lambda k: (fp_add(FMT_FP32, d32[k], a32[k][0], frm, False), a32[k][1])),
            (18, True, lambda k: (fp_add(FMT_FP32, d32[k], a32[k][0], frm, True), a32[k][1])),
            (3, False, lambda k: (fp_mul(FMT_FP32, b32[k][0], a32[k][0], frm), a32[k][1] | b32[k][1])),
            (9, False, lambda k: (fp_fma(FMT_FP32, a32[k][0], b32[k][0], d32[k], frm, False, False), a32[k][1] | b32[k][1])),
            (10, False, lambda k: (fp_fma(FMT_FP32, a32[k][0], b32[k][0], d32[k], frm, True, True), a32[k][1] | b32[k][1])),
            (11, False, lambda k: (fp_fma(FMT_FP32, a32[k][0], b32[k][0], d32[k], frm, False, True), a32[k][1] | b32[k][1])),
            (12, False, lambda k: (fp_fma(FMT_FP32, a32[k][0], b32[k][0], d32[k], frm, True, False), a32[k][1] | b32[k][1])),
        ]:
            out32, fl = [], 0
            for k in range(4):
                (rk, fk), pf = fn(k)
                out32.append(rk)
                fl |= fk | pf
            vs2_lo = pack32(d32[:2]) if wide_vs2 else pack16(b16)
            vs2_hi = pack32(d32[2:])
            vd_lo = pack32(d32[:2])
            add_v(op, 1, frm, 1, 0, 0, pack16(a16), vs2_lo, vs2_hi, vd_lo, 0xF, 0xF, 0xFF, 0xFF, pack32(out32[:2]), pack32(out32[2:]), 0, fl, 10, f"fp16_widen_{op}")

    # 5. Zvfbfwma: vfwmaccbf16 (OP_WMACC_BF16 = 43, exact latency = 10)
    for idx in range(25):
        frm = idx % 5
        a_bf = [BF16_CORNERS[(idx * 3 + k) % len(BF16_CORNERS)] if idx < 12 else rng.getrandbits(16) for k in range(4)]
        b_bf = [BF16_CORNERS[(idx * 5 + k + 4) % len(BF16_CORNERS)] if idx < 12 else rng.getrandbits(16) for k in range(4)]
        d32 = [FP32_BF16_BOUNDARIES[(idx * 2 + k) % len(FP32_BF16_BOUNDARIES)] if idx < 12 else rng.getrandbits(32) for k in range(4)]
        act = 0xF if idx % 3 else (1 + (idx % 14))
        out32, fl = [], 0
        for k in range(4):
            a32, fa = fp_convert(FMT_BF16, FMT_FP32, a_bf[k], frm)
            b32, fb = fp_convert(FMT_BF16, FMT_FP32, b_bf[k], frm)
            rk, fk = fp_fma(FMT_FP32, a32, b32, d32[k], frm, False, False)
            out32.append(rk)
            if (act >> k) & 1:
                fl |= fa | fb | fk
        add_v(43, 1, frm, 1, 0, 0, pack16(a_bf), pack16(b_bf), pack32(d32[2:]), pack32(d32[:2]), 0xF, act, 0xFF, 0xFF, pack32(out32[:2]), pack32(out32[2:]), 0, fl, 10, f"vfwmaccbf16.{frm}")

    # 6. Zvfbfmin: vfwcvtbf16.f.f.v (41) and vfncvtbf16.f.f.w (42) (exact latency = 6)
    for idx in range(len(BF16_CORNERS) // 4 + 6):
        frm = idx % 5
        src = [BF16_CORNERS[(idx * 4 + k) % len(BF16_CORNERS)] if idx < 6 else rng.getrandbits(16) for k in range(4)]
        out32, fl = [], 0
        for k in range(4):
            rk, fk = fp_convert(FMT_BF16, FMT_FP32, src[k], frm)
            out32.append(rk)
            fl |= fk
        add_v(41, 1, frm, 1, 0, 0, 0, pack16(src), 0, 0, 0xF, 0xF, 0xFF, 0xFF, pack32(out32[:2]), pack32(out32[2:]), 0, fl, 6, f"vfwcvtbf16.{frm}")

    for idx in range(len(FP32_BF16_BOUNDARIES) // 4 + 10):
        for frm in range(5):
            src = [FP32_BF16_BOUNDARIES[(idx * 4 + k) % len(FP32_BF16_BOUNDARIES)] if idx < 10 else rng.getrandbits(32) for k in range(4)]
            out16, fl = [], 0
            for k in range(4):
                rk, fk = fp_convert(FMT_FP32, FMT_BF16, src[k], frm)
                out16.append(rk)
                fl |= fk
            add_v(42, 1, frm, 0, 1, 0, 0, pack32(src[:2]), pack32(src[2:]), 0, 0xF, 0xF, 0xFF, 0, pack16(out16), 0, 0, fl, 6, f"vfncvtbf16.{frm}")

    # 7. Zvfh conversions: SEW=16 single/widening/narrowing (including ROD) & SEW=8 (8->16 and 16->8) (exact latency = 6)
    # Cover ALL 26 FP16_CORNERS (including +-Inf, +-qNaN, +-sNaN) for FP16->int16, FP16->int32, and FP16->int8.
    corner_chunks4 = [
        [FP16_CORNERS[(base + k) % len(FP16_CORNERS)] for k in range(4)]
        for base in range(0, len(FP16_CORNERS), 4)
    ]
    corner_chunks8 = [
        [FP16_CORNERS[(base + k) % len(FP16_CORNERS)] for k in range(8)]
        for base in range(0, len(FP16_CORNERS), 8)
    ]
    for frm in range(5):
        i16_4 = [0, 1, 0xFFFF, 0x7FFF] if frm == 0 else [0x8000, 1234, 0xFFFE, 0x7FFE]
        # 16->16 FP16->I16 across all 26 corners
        for cidx, h4 in enumerate(corner_chunks4):
            for op, fn in [
                (31, lambda x: fp_to_int(FMT_FP16, x, 16, False, frm)),
                (32, lambda x: fp_to_int(FMT_FP16, x, 16, True, frm)),
                (35, lambda x: fp_to_int(FMT_FP16, x, 16, False, 1)),
                (36, lambda x: fp_to_int(FMT_FP16, x, 16, True, 1)),
            ]:
                out, fl = [], 0
                for k in range(4):
                    rk, fk = fn(h4[k])
                    out.append(rk); fl |= fk
                add_v(op, 1, frm, 0, 0, 0, 0, pack16(h4), 0, 0, 0xF, 0xF, 0xFF, 0, pack16(out), 0, 0, fl, 6, f"vfcvt16_toint_{op}_c{cidx}")
            # 16->32 FP16->I32 across all 26 corners (catches +-Inf / +-NaN overflow handling)
            for op, sgn, r_eff in [(31, False, frm), (32, True, frm), (35, False, 1), (36, True, 1)]:
                out, fl = [], 0
                for k in range(4):
                    rk, fk = fp_to_int(FMT_FP16, h4[k], 32, sgn, r_eff)
                    out.append(rk); fl |= fk
                add_v(op, 1, frm, 1, 0, 0, 0, pack16(h4), 0, 0, 0xF, 0xF, 0xFF, 0xFF, pack32(out[:2]), pack32(out[2:]), 0, fl, 6, f"vfwcvt_i32_f16_{op}_c{cidx}")
        for op, sgn in [(33, False), (34, True)]:
            out, fl = [], 0
            for k in range(4):
                rk, fk = int_to_fp(FMT_FP16, i16_4[k], 16, sgn, frm)
                out.append(rk); fl |= fk
            add_v(op, 1, frm, 0, 0, 0, 0, pack16(i16_4), 0, 0, 0xF, 0xF, 0xFF, 0, pack16(out), 0, 0, fl, 6, f"vfcvt16_fromint_{op}")
        # 32->16 I32->FP16 and FP32->FP16 ROD
        i32_4 = [0, 65504, 65520, 0xFFFFFFFF]
        for op, sgn in [(33, False), (34, True)]:
            out, fl = [], 0
            for k in range(4):
                rk, fk = int_to_fp(FMT_FP16, i32_4[k], 32, sgn, frm)
                out.append(rk); fl |= fk
            add_v(op, 1, frm, 0, 1, 0, 0, pack32(i32_4[:2]), pack32(i32_4[2:]), 0, 0xF, 0xF, 0xFF, 0, pack16(out), 0, 0, fl, 6, f"vfncvt_f16_i32_{op}")
        f32_4 = [0x3F800001, 0x3F801000, 0x477FE001, 0x33000001]
        out, fl = [], 0
        for k in range(4):
            rk, fk = fp_convert(FMT_FP32, FMT_FP16, f32_4[k], 6)
            out.append(rk); fl |= fk
        add_v(38, 1, frm, 0, 1, 0, 0, pack32(f32_4[:2]), pack32(f32_4[2:]), 0, 0xF, 0xF, 0xFF, 0, pack16(out), 0, 0, fl, 6, "vfncvt_rod_f16_f32")

        # SEW=8: 8->16 (vfwcvt.f.{x,xu}.v) and 16->8 (vfncvt.{x,xu,rtz}.f.w) across all 26 corners
        i8_8 = [0, 1, 127, 128, 255, 64, 192, 3]
        for op, sgn in [(33, False), (34, True)]:
            out = [int_to_fp(FMT_FP16, x, 8, sgn, frm)[0] for x in i8_8]
            add_v(op, 0, frm, 1, 0, 0, 0, pack8(i8_8), 0, 0, 0xF, 0xF, 0xFF, 0xFF, pack16(out[:4]), pack16(out[4:]), 0, 0, 6, f"vfwcvt_f16_i8_{op}")
        for cidx, h8 in enumerate(corner_chunks8):
            for op, sgn, r_eff in [(31, False, frm), (32, True, frm), (35, False, 1), (36, True, 1)]:
                out, fl = [], 0
                for k in range(8):
                    rk, fk = fp_to_int(FMT_FP16, h8[k], 8, sgn, r_eff)
                    out.append(rk); fl |= fk
                add_v(op, 0, frm, 0, 1, 0, 0, pack16(h8[:4]), pack16(h8[4:]), 0, 0xF, 0xF, 0xFF, 0, pack8(out), 0, 0, fl, 6, f"vfncvt_i8_f16_{op}_c{cidx}")

    return vecs


# ---------------------------------------------------------------------------
# Full-core RV64 program builder (Zbc + Zfh + Zfbfmin + Zvfh + Zvfbfmin + Zvfbfwma)
# ---------------------------------------------------------------------------

def build_core_e2e_program():
    """Assemble an in-memory RV64 test program and compute exact golden memory expectations."""
    code: list[int] = []
    data = bytearray(4096)  # Data at 0x2000, Pool at 0x3000, Results at 0x4000
    TRAP_BASE = 0x1000
    DATA_BASE = 0x2000
    POOL_BASE = 0x3000
    RES_BASE = 0x4000
    expected_qwords: list[tuple[int, int, str]] = []

    def emit(w: int):
        code.append(w & 0xFFFFFFFF)

    def li(rd: int, val: int):
        val &= 0xFFFFFFFFFFFFFFFF
        if -(1 << 11) <= (val - (1 << 64) if val >= (1 << 63) else val) < (1 << 11):
            emit(enc_i(val, 0, 0, rd, 0x13))
            return
        # Load 64-bit constant from data pool for simplicity and zero bit-twiddling bugs
        off = len(pool) * 8
        pool.append(val)
        # x28 holds POOL_BASE (0x2800)
        emit(enc_i(off, 28, 3, rd, 0x03))  # ld rd, off(x28)

    pool: list[int] = []

    def put_data_qword(offset: int, val: int):
        data[offset:offset + 8] = (val & 0xFFFFFFFFFFFFFFFF).to_bytes(8, "little")

    def store_res(reg: int, slot: int, exp_val: int, label: str):
        emit(enc_s(slot * 8, reg, 29, 3, 0x23))  # sd reg, slot*8(x29)
        expected_qwords.append((RES_BASE + slot * 8, exp_val & 0xFFFFFFFFFFFFFFFF, label))

    def set_frm(rm: int):
        emit(enc_i(rm, 0, 0, 1, 0x13))          # addi x1, x0, rm
        emit(enc_i(0x002, 1, 1, 0, 0x73))       # csrrw x0, frm, x1
        emit(enc_i(0x001, 0, 1, 0, 0x73))       # csrrw x0, fflags, x0

    def read_fflags(rd: int):
        emit(enc_i(0x001, 0, 2, rd, 0x73))      # csrrs rd, fflags, x0

    # Prologue: enable FS=Dirty (bits 14:13 = 3) and VS=Dirty (bits 10:9 = 3) in mstatus (0x300)
    emit(enc_u(0x6, 1, 0x37))                   # lui x1, 0x6 (0x6000 = FS=3)
    emit(enc_i(0x600, 1, 0, 1, 0x13))           # addi x1, x1, 0x600 (VS=3)
    emit(enc_i(0x300, 1, 2, 0, 0x73))           # csrrs x0, mstatus, x1
    # Set mtvec = TRAP_BASE (0x1000)
    emit(enc_u(TRAP_BASE >> 12, 1, 0x37))
    emit(enc_i(0x305, 1, 1, 0, 0x73))           # csrrw x0, mtvec, x1
    # Set x27 = DATA_BASE (0x2000), x28 = POOL_BASE (0x3000), x29 = RES_BASE (0x4000)
    emit(enc_u(DATA_BASE >> 12, 27, 0x37))
    emit(enc_u(POOL_BASE >> 12, 28, 0x37))
    emit(enc_u(RES_BASE >> 12, 29, 0x37))

    slot = 0

    # --- 1. Scalar Zbc: clmul, clmulr, clmulh ---
    zbc_pairs = [
        (0x0000000000000000, 0xFFFFFFFFFFFFFFFF),
        (0x0000000000000001, 0x8000000000000001),
        (0xFFFFFFFFFFFFFFFF, 0xFFFFFFFFFFFFFFFF),
        (0x123456789ABCDEF0, 0xFEDCBA9876543211),
        (0x8000000000000000, 0x8000000000000000),
    ]
    for idx, (za, zb) in enumerate(zbc_pairs):
        li(1, za)
        li(2, zb)
        lo, rev, hi = clmul_ref(za, zb)
        emit(enc_r(0x05, 2, 1, 1, 3, 0x33))  # clmul x3, x1, x2
        emit(enc_r(0x05, 2, 1, 2, 4, 0x33))  # clmulr x4, x1, x2
        emit(enc_r(0x05, 2, 1, 3, 5, 0x33))  # clmulh x5, x1, x2
        store_res(3, slot, lo, f"clmul_{idx}"); slot += 1
        store_res(4, slot, rev, f"clmulr_{idx}"); slot += 1
        store_res(5, slot, hi, f"clmulh_{idx}"); slot += 1

    # --- 2. Scalar Zfh + Zfbfmin: flh/fsh, fadd.h, fmadd.h, fdiv.h, fsqrt.h, fcvt, fcvt.bf16.s, fcvt.s.bf16 ---
    put_data_qword(0x00, (0x4200 << 48) | (0x4000 << 32) | (0x3E00 << 16) | 0x3C00)
    emit(enc_i(0, 27, 1, 1, 0x07))     # flh f1, 0(x27) -> 1.0 (0x3C00)
    emit(enc_i(2, 27, 1, 2, 0x07))     # flh f2, 2(x27) -> 1.5 (0x3E00)
    emit(enc_i(4, 27, 1, 3, 0x07))     # flh f3, 4(x27) -> 2.0 (0x4000)
    set_frm(0)
    emit(enc_r4(3, 2, 2, 1, 7, 4, 0x43))  # fmadd.h f4, f1, f2, f3 (1.0*1.5 + 2.0 = 3.5 = 0x4300)
    emit(enc_r(0x72, 0, 4, 0, 6, 0x53))   # fmv.x.h x6, f4
    store_res(6, slot, 0x4300, "fmadd.h"); slot += 1
    emit(enc_r(0x0E, 2, 3, 7, 5, 0x53))   # fdiv.h f5, f3, f2 (2.0 / 1.5 = 1.333... = 0x3D55, NX)
    read_fflags(7)
    emit(enc_r(0x72, 0, 5, 0, 6, 0x53))
    dv, dfl = fp_div(FMT_FP16, 0x4000, 0x3E00, 0)
    store_res(6, slot, dv, "fdiv.h"); slot += 1
    store_res(7, slot, dfl, "fdiv.h.flags"); slot += 1
    set_frm(0)
    emit(enc_r(0x2E, 0, 3, 7, 5, 0x53))   # fsqrt.h f5, f3 (sqrt(2.0))
    read_fflags(7)
    emit(enc_r(0x72, 0, 5, 0, 6, 0x53))
    sv, sfl = fp_sqrt(FMT_FP16, 0x4000, 0)
    store_res(6, slot, sv, "fsqrt.h"); slot += 1
    store_res(7, slot, sfl, "fsqrt.h.flags"); slot += 1
    # Zfbfmin: fcvt.bf16.s (tininess-after-rounding case 0x007F8000 in RNE -> 0x0080, UF|NX=3)
    li(1, 0x007F8000)
    emit(enc_r(0x78, 0, 1, 0, 10, 0x53))  # fmv.w.x f10, x1
    set_frm(0)
    emit(enc_r(0x22, 8, 10, 7, 11, 0x53)) # fcvt.bf16.s f11, f10, dyn
    read_fflags(7)
    emit(enc_r(0x72, 0, 11, 0, 6, 0x53))
    bv, bfl = fp_convert(FMT_FP32, FMT_BF16, 0x007F8000, 0)
    store_res(6, slot, bv, "fcvt.bf16.s.tiny"); slot += 1
    store_res(7, slot, bfl, "fcvt.bf16.s.tiny.flags"); slot += 1
    # fcvt.s.bf16 on BF16 sNaN 0x7F81 -> 0x7FC00000, NV
    li(1, 0x7F81)
    emit(enc_r(0x7A, 0, 1, 0, 12, 0x53))  # fmv.h.x f12, x1
    set_frm(0)
    emit(enc_r(0x20, 6, 12, 0, 13, 0x53)) # fcvt.s.bf16 f13, f12
    read_fflags(7)
    emit(enc_r(0x70, 0, 13, 0, 6, 0x53))  # fmv.x.w x6, f13
    store_res(6, slot, 0x7FC00000, "fcvt.s.bf16.snan"); slot += 1
    store_res(7, slot, FLAG_NV, "fcvt.s.bf16.snan.flags"); slot += 1

    # --- 3. Vector Zvfh: SEW=16 LMUL=m1 (vl=8 on VLEN=128) + masked vfadd, vfmacc, vfredosum, vfwredosum, vfwmacc, vfmv.f.s, vfslide1up ---
    # Prepare 16-byte vectors in DATA_BASE:
    # 0x100: v2 (8 FP16), 0x110: v3 (8 FP16), 0x120: v4 (8 FP16), 0x130: mask (0xA5)
    v2_h = [0x3C00, 0x4000, 0x4200, 0x4400, 0xBC00, 0x3800, 0x0001, 0x7BFF]  # 1,2,3,4,-1,0.5,min_sub,max
    v3_h = [0x3E00, 0x3C00, 0x4000, 0xBC00, 0x4000, 0x3800, 0x0001, 0x3C00]  # 1.5,1,2,-1,2,0.5,min_sub,1
    v4_h = [0x4000, 0x4000, 0x4000, 0x4000, 0x4000, 0x4000, 0x4000, 0x4000]
    mask_byte = 0xB5  # bits 0,2,4,5,7 active
    put_data_qword(0x100, sum((v2_h[i] << (16 * i)) for i in range(4)))
    put_data_qword(0x108, sum((v2_h[i + 4] << (16 * i)) for i in range(4)))
    put_data_qword(0x110, sum((v3_h[i] << (16 * i)) for i in range(4)))
    put_data_qword(0x118, sum((v3_h[i + 4] << (16 * i)) for i in range(4)))
    put_data_qword(0x120, sum((v4_h[i] << (16 * i)) for i in range(4)))
    put_data_qword(0x128, sum((v4_h[i + 4] << (16 * i)) for i in range(4)))
    put_data_qword(0x130, mask_byte)

    # vsetivli x0, 8, e16, m1, ta, ma (vtypei = 0xC8)
    emit(enc_vsetivli(0, 8, 0xC8))
    emit(enc_i(0x130, 27, 0, 10, 0x13)); emit(enc_vle(0, 10, 0))   # vle8 v0 (mask)
    emit(enc_i(0x100, 27, 0, 10, 0x13)); emit(enc_vle(2, 10, 5))   # vle16 v2
    emit(enc_i(0x110, 27, 0, 10, 0x13)); emit(enc_vle(3, 10, 5))   # vle16 v3
    emit(enc_i(0x120, 27, 0, 10, 0x13)); emit(enc_vle(4, 10, 5))   # vle16 v4

    # Masked vfadd.vv v4, v2, v3, v0.t (vm=0)
    set_frm(0)
    emit(enc_v(0x00, 0, 2, 3, 1, 4))  # vfadd.vv v4, v2, v3, v0.t
    emit(enc_i(slot * 8, 29, 0, 11, 0x13)); emit(enc_vse(4, 11, 5))
    exp_add = [fp_add(FMT_FP16, v2_h[i], v3_h[i], 0)[0] if ((mask_byte >> i) & 1) else v4_h[i] for i in range(8)]
    expected_qwords.append((RES_BASE + slot * 8, sum((exp_add[i] << (16 * i)) for i in range(4)), "vfadd.h.m.lo")); slot += 1
    expected_qwords.append((RES_BASE + slot * 8, sum((exp_add[i + 4] << (16 * i)) for i in range(4)), "vfadd.h.m.hi")); slot += 1

    # vfmv.f.s f14, v4 -> NaN-boxed element 0!
    emit(enc_v(0x10, 1, 4, 0, 1, 14))
    emit(enc_r(0x72, 0, 14, 0, 6, 0x53))
    store_res(6, slot, exp_add[0], "vfmv.f.s.h"); slot += 1

    # vfredosum.vs v5, v2, v3 (ordered FP16 sum starting from v3[0])
    set_frm(0)
    emit(enc_v(0x03, 1, 2, 3, 1, 5))
    emit(enc_v(0x10, 1, 5, 0, 1, 14))
    emit(enc_r(0x72, 0, 14, 0, 6, 0x53))
    acc16 = v3_h[0]
    for x in v2_h:
        acc16, _ = fp_add(FMT_FP16, acc16, x, 0)
    store_res(6, slot, acc16, "vfredosum.h"); slot += 1

    # vfwredosum.vs v6, v2, v10 (widening FP16 -> FP32 ordered reduction, acc in v10[0] = 0x3F800000)
    put_data_qword(0x140, 0x3F800000)
    emit(enc_i(0x140, 27, 0, 10, 0x13)); emit(enc_vle(10, 10, 6))
    set_frm(0)
    emit(enc_v(0x33, 1, 2, 10, 1, 6))
    emit(enc_i(slot * 8, 29, 0, 11, 0x13)); emit(enc_vse(6, 11, 6))
    acc32 = 0x3F800000
    for x in v2_h:
        xw, _ = fp_convert(FMT_FP16, FMT_FP32, x, 0)
        acc32, _ = fp_add(FMT_FP32, acc32, xw, 0)
    # Only check low 32 bits of slot (vse32 writes 16B; check word 0 via lw!)
    emit(enc_i(slot * 8, 29, 6, 6, 0x03))  # lwu x6, slot*8(x29)
    slot += 2  # skip past 16B vse scratch
    store_res(6, slot, acc32, "vfwredosum.h"); slot += 1

    # --- 4. Vector Zvfbfmin & Zvfbfwma: LMUL=m1 (vl=8, SEW=16 -> dest EMUL=m2 FP32!) ---
    bf_a = [0x3F80, 0x4000, 0x4040, 0xBF80, 0x0001, 0x007F, 0x7F7F, 0x7FC0]
    bf_b = [0x4000, 0x3FC0, 0xBF80, 0x4000, 0x3F80, 0x4000, 0x3F80, 0x3F80]
    acc_w = [0x3F000000, 0x3F800000, 0x40000000, 0xBF800000, 0x00000000, 0x007F8000, 0x7F7F0000, 0x3F800000]
    put_data_qword(0x200, sum((bf_a[i] << (16 * i)) for i in range(4)))
    put_data_qword(0x208, sum((bf_a[i + 4] << (16 * i)) for i in range(4)))
    put_data_qword(0x210, sum((bf_b[i] << (16 * i)) for i in range(4)))
    put_data_qword(0x218, sum((bf_b[i + 4] << (16 * i)) for i in range(4)))
    for w in range(4):
        put_data_qword(0x220 + w * 8, (acc_w[2 * w + 1] << 32) | acc_w[2 * w])

    emit(enc_vsetivli(0, 8, 0xC8))  # e16, m1, ta, ma
    emit(enc_i(0x200, 27, 0, 10, 0x13)); emit(enc_vle(8, 10, 5))   # v8 = bf_a
    emit(enc_i(0x210, 27, 0, 10, 0x13)); emit(enc_vle(9, 10, 5))   # v9 = bf_b
    # Load v16, v17 (EMUL=m2 FP32)
    emit(enc_vsetivli(0, 8, 0xD1))  # e32, m2, ta, ma
    emit(enc_i(0x220, 27, 0, 10, 0x13)); emit(enc_vle(16, 10, 6))  # v16..v17 = acc_w

    # Back to e16, m1 for Zvfbfmin & Zvfbfwma
    emit(enc_vsetivli(0, 8, 0xC8))
    # vfwcvtbf16.f.f.v v12, v8 (widening BF16->FP32 into v12..v13)
    set_frm(0)
    emit(enc_v(0x12, 1, 8, 0x0D, 1, 12))
    emit(enc_vsetivli(0, 8, 0xD1))  # e32, m2 to store v12..v13
    emit(enc_i(slot * 8, 29, 0, 11, 0x13)); emit(enc_vse(12, 11, 6))
    exp_bfw = [fp_convert(FMT_BF16, FMT_FP32, x, 0)[0] for x in bf_a]
    for w in range(4):
        expected_qwords.append((RES_BASE + slot * 8, (exp_bfw[2 * w + 1] << 32) | exp_bfw[2 * w], f"vfwcvtbf16.w{w}"))
        slot += 1

    # vfncvtbf16.f.f.w v14, v16 (narrowing FP32->BF16 from v16..v17 with RNE)
    emit(enc_vsetivli(0, 8, 0xC8))
    set_frm(0)
    emit(enc_v(0x12, 1, 16, 0x1D, 1, 14))
    read_fflags(7)
    emit(enc_i(slot * 8, 29, 0, 11, 0x13)); emit(enc_vse(14, 11, 5))
    exp_bfn = [fp_convert(FMT_FP32, FMT_BF16, x, 0) for x in acc_w]
    exp_bfn_fl = 0
    for _, fl in exp_bfn:
        exp_bfn_fl |= fl
    expected_qwords.append((RES_BASE + slot * 8, sum((exp_bfn[i][0] << (16 * i)) for i in range(4)), "vfncvtbf16.lo")); slot += 1
    expected_qwords.append((RES_BASE + slot * 8, sum((exp_bfn[i + 4][0] << (16 * i)) for i in range(4)), "vfncvtbf16.hi")); slot += 1
    store_res(7, slot, exp_bfn_fl, "vfncvtbf16.flags"); slot += 1

    # vfwmaccbf16.vv v16, v8, v9, v0.t (masked widening BF16 FMA into v16..v17!)
    set_frm(0)
    emit(enc_v(0x3B, 0, 9, 8, 1, 16))
    emit(enc_vsetivli(0, 8, 0xD1))  # e32, m2 to store v16..v17
    emit(enc_i(slot * 8, 29, 0, 11, 0x13)); emit(enc_vse(16, 11, 6))
    exp_wma = []
    for i in range(8):
        if (mask_byte >> i) & 1:
            a32, _ = fp_convert(FMT_BF16, FMT_FP32, bf_a[i], 0)
            b32, _ = fp_convert(FMT_BF16, FMT_FP32, bf_b[i], 0)
            r32, _ = fp_fma(FMT_FP32, a32, b32, acc_w[i], 0)
            exp_wma.append(r32)
        else:
            exp_wma.append(acc_w[i])
    for w in range(4):
        expected_qwords.append((RES_BASE + slot * 8, (exp_wma[2 * w + 1] << 32) | exp_wma[2 * w], f"vfwmaccbf16.vv.w{w}"))
        slot += 1

    # vfwmaccbf16.vf v18, f15, v9 with UNBOXED scalar FPR f15 -> must substitute canonical BF16 qNaN 0x7FC0!
    li(1, 0x0000123400003F80)             # improperly boxed!
    emit(enc_r(0x79, 0, 1, 0, 15, 0x53))  # fmv.d.x f15, x1
    emit(enc_vsetivli(0, 8, 0xD1))
    emit(enc_i(0x220, 27, 0, 10, 0x13)); emit(enc_vle(18, 10, 6))  # v18..v19 = acc_w
    emit(enc_vsetivli(0, 8, 0xC8))
    set_frm(0)
    emit(enc_v(0x3B, 1, 9, 15, 5, 18))    # vfwmaccbf16.vf v18, f15, v9
    emit(enc_vsetivli(0, 8, 0xD1))
    emit(enc_i(slot * 8, 29, 0, 11, 0x13)); emit(enc_vse(18, 11, 6))
    for w in range(4):
        expected_qwords.append((RES_BASE + slot * 8, 0x7FC000007FC00000, f"vfwmaccbf16.vf.unboxed.w{w}"))
        slot += 1

    # Also test LMUL=m2 FP16 streaming vfmacc.vv (exercises dual-FMA DitDahA1VectorFmaOnly)
    emit(enc_vsetivli(0, 16, 0xC9))       # e16, m2, ta, ma (vl=16)
    emit(enc_i(0x100, 27, 0, 10, 0x13)); emit(enc_vle(20, 10, 5))  # v20..v21 (2*16B = v2_h, v3_h)
    emit(enc_i(0x110, 27, 0, 10, 0x13)); emit(enc_vle(22, 10, 5))  # v22..v23 (v3_h, v4_h)
    emit(enc_i(0x120, 27, 0, 10, 0x13)); emit(enc_vle(24, 10, 5))  # v24..v25 (v4_h, mask...)
    set_frm(0)
    emit(enc_v(0x2C, 1, 20, 22, 1, 24))   # vfmacc.vv v24, v22, v20 (LMUL=m2!)
    emit(enc_i(slot * 8, 29, 0, 11, 0x13)); emit(enc_vse(24, 11, 5))
    v20_h = v2_h + v3_h
    v22_h = v3_h + v4_h
    v24_h = v4_h + [mask_byte, 0, 0, 0, 0, 0, 0, 0]
    exp_m2 = [fp_fma(FMT_FP16, v22_h[i], v20_h[i], v24_h[i], 0)[0] for i in range(16)]
    for w in range(4):
        expected_qwords.append((RES_BASE + slot * 8, sum((exp_m2[4 * w + k] << (16 * k)) for k in range(4)), f"vfmacc.h.m2.w{w}"))
        slot += 1

    # vfwmaccbf16.vv v16, v17, v17 (legal upper-half overlap vs1==vs2==vd+LMUL -> exact FP32 result, no trap!)
    emit(enc_vsetivli(0, 8, 0xD1))  # e32, m2 to load v16..v17 = acc_w
    emit(enc_i(0x220, 27, 0, 10, 0x13)); emit(enc_vle(16, 10, 6))
    emit(enc_vsetivli(0, 8, 0xC8))  # e16, m1
    emit(enc_i(0, 0, 0, 20, 0x13))  # x20 = 0 (trap cause)
    set_frm(0)
    emit(enc_v(0x3B, 1, 17, 17, 1, 16))  # vfwmaccbf16.vv v16, v17, v17
    store_res(20, slot, 0, "legal_bf16_wma_upper_overlap_no_trap"); slot += 1
    emit(enc_vsetivli(0, 8, 0xD1))  # e32, m2 to store v16..v17
    emit(enc_i(slot * 8, 29, 0, 11, 0x13)); emit(enc_vse(16, 11, 6))
    v17_bf = [(acc_w[4 + (i // 2)] >> (16 * (i % 2))) & 0xFFFF for i in range(8)]
    exp_wma_ov = []
    for i in range(8):
        s32, _ = fp_convert(FMT_BF16, FMT_FP32, v17_bf[i], 0)
        r32, _ = fp_fma(FMT_FP32, s32, s32, acc_w[i], 0)
        exp_wma_ov.append(r32)
    for w in range(4):
        expected_qwords.append((RES_BASE + slot * 8, (exp_wma_ov[2 * w + 1] << 32) | exp_wma_ov[2 * w], f"vfwmaccbf16.vv.upper_ov.w{w}"))
        slot += 1

    # --- 5. Negative-control illegal-instruction trap checks (each MUST trap with mcause == 2) ---
    # 5a. vfwcvtbf16.f.f.v at SEW=32
    emit(enc_vsetivli(0, 4, 0xD0))        # e32, m1
    emit(enc_i(0, 0, 0, 20, 0x13))        # x20 = 0
    emit(enc_v(0x12, 1, 8, 0x0D, 1, 12))  # illegal at SEW=32
    store_res(20, slot, 2, "illegal_bf16_sew32_trap"); slot += 1
    # 5b. vfwmaccbf16.vv with LMUL=8 (EMUL=16 illegal)
    emit(enc_vsetivli(0, 4, 0xCB))        # e16, m8 (vma=1,vta=1,sew=1,lmul=3)
    emit(enc_i(0, 0, 0, 20, 0x13))
    emit(enc_v(0x3B, 1, 8, 16, 1, 24))    # illegal at LMUL=8
    store_res(20, slot, 2, "illegal_bf16_wma_lmul8_trap"); slot += 1
    # 5c. Masked vfwmaccbf16.vv with vd==v0 (mask overlap illegal)
    emit(enc_vsetivli(0, 4, 0xC8))        # e16, m1
    emit(enc_i(0, 0, 0, 20, 0x13))
    emit(enc_v(0x3B, 0, 2, 3, 1, 0))      # vm=0, vd=v0 -> illegal
    store_res(20, slot, 2, "illegal_bf16_wma_masked_v0_trap"); slot += 1
    # 5c2. vfwmaccbf16.vv with lower-half overlap vs1==vd (illegal)
    emit(enc_vsetivli(0, 4, 0xC8))        # e16, m1
    emit(enc_i(0, 0, 0, 20, 0x13))
    emit(enc_v(0x3B, 1, 9, 16, 1, 16))    # vs1=16 == vd=16 -> illegal
    store_res(20, slot, 2, "illegal_bf16_wma_lower_overlap_trap"); slot += 1
    # 5d. Vector FP op with reserved dynamic frm=5
    set_frm(5)
    emit(enc_i(0, 0, 0, 20, 0x13))
    emit(enc_v(0x00, 1, 2, 3, 1, 4))      # vfadd.vv v4, v2, v3 with frm=5 -> illegal
    store_res(20, slot, 2, "illegal_vec_fp_reserved_frm_trap"); slot += 1
    set_frm(0)

    # Done marker: store 0xCAFEBABE12345678 to RES_BASE + 0x700 and execute ecall
    li(1, 0xCAFEBABE12345678)
    emit(enc_s(0x700, 1, 29, 3, 0x23))
    emit(0x00000073)  # ecall

    # Trap handler at TRAP_BASE (0x1000):
    # If mcause == 2 (illegal insn), record x20 = mcause, mepc += 4, mret.
    # Otherwise (ecall = 11), write done sentinel at RES_BASE + 0x708 and spin.
    trap_code = [
        enc_i(0x342, 0, 2, 20, 0x73),       # csrr x20, mcause
        enc_i(2, 0, 0, 21, 0x13),           # addi x21, x0, 2
        # bne x20, x21, +20 (to halt at TRAP_BASE + 28)
        ((0 << 31) | (0 << 25) | (21 << 20) | (20 << 15) | (1 << 12) | (10 << 8) | (0 << 7) | 0x63),
        enc_i(0x341, 0, 2, 21, 0x73),       # csrr x21, mepc
        enc_i(4, 21, 0, 21, 0x13),          # addi x21, x21, 4
        enc_i(0x341, 21, 1, 0, 0x73),       # csrw mepc, x21
        0x30200073,                         # mret
        # halt loop (pc = TRAP_BASE + 28): write 1 to RES_BASE + 0x708 and j .
        enc_i(1, 0, 0, 21, 0x13),
        enc_s(0x708, 21, 29, 3, 0x23),
        0x0000006F,                         # j .
    ]

    # Build flat 32 KiB memory image
    mem = bytearray(32768)
    for i, w in enumerate(code):
        mem[4 * i:4 * i + 4] = w.to_bytes(4, "little")
    for i, w in enumerate(trap_code):
        mem[TRAP_BASE + 4 * i:TRAP_BASE + 4 * i + 4] = w.to_bytes(4, "little")
    mem[DATA_BASE:DATA_BASE + len(data)] = data
    for i, q in enumerate(pool):
        mem[POOL_BASE + 8 * i:POOL_BASE + 8 * i + 8] = q.to_bytes(8, "little")

    return bytes(mem), expected_qwords


# ---------------------------------------------------------------------------
# C++ Verilator testbench generators
# ---------------------------------------------------------------------------

CPP_SCALAR_FPU = r"""
#include <cstdint>
#include <cstdio>
#include <fstream>
#include <iostream>
#include <sstream>
#include <string>
#include "VDitDahA1Fpu.h"
#include "verilated.h"

int main(int argc, char** argv) {
  Verilated::commandArgs(argc, argv);
  if (argc < 2) { std::cerr << "usage: tb vectors.txt\n"; return 2; }
  std::ifstream fin(argv[1]);
  VDitDahA1Fpu dut;
  auto tick = [&]() {
    dut.clock = 0; dut.eval();
    dut.clock = 1; dut.eval();
  };
  dut.reset = 1; dut.input_valid = 0; dut.output_ready = 1;
  for (int i = 0; i < 4; ++i) tick();
  dut.reset = 0; tick();

  std::string line;
  uint64_t total = 0, mismatches = 0;
  while (std::getline(fin, line)) {
    if (line.empty()) continue;
    uint32_t insn, rm, exp_fl;
    uint64_t a, b, c, exp_val;
    std::string tag;
    std::istringstream iss(line);
    iss >> std::hex >> insn >> a >> b >> c >> rm >> exp_val >> exp_fl >> tag;
    while (!dut.input_ready) tick();
    dut.input_valid = 1;
    dut.input_bits_instruction = insn;
    dut.input_bits_a = a;
    dut.input_bits_b = b;
    dut.input_bits_c = c;
    dut.input_bits_roundingMode = rm;
    tick();
    dut.input_valid = 0;
    int wait = 0;
    while (!dut.output_valid && wait < 100) { tick(); ++wait; }
    if (!dut.output_valid) {
      std::printf("TIMEOUT tag=%s insn=%08x\n", tag.c_str(), insn);
      ++mismatches;
    } else if (dut.output_bits_value != exp_val || dut.output_bits_flags != exp_fl) {
      if (mismatches < 20) {
        std::printf("MISMATCH tag=%s insn=%08x rm=%u a=%016llx b=%016llx c=%016llx got=(%016llx,%02x) exp=(%016llx,%02x)\n",
          tag.c_str(), insn, rm, (unsigned long long)a, (unsigned long long)b, (unsigned long long)c,
          (unsigned long long)dut.output_bits_value, dut.output_bits_flags,
          (unsigned long long)exp_val, exp_fl);
      }
      ++mismatches;
    }
    tick();
    ++total;
  }
  std::printf("SCALAR_FPU total=%llu mismatches=%llu\n", (unsigned long long)total, (unsigned long long)mismatches);
  return mismatches == 0 ? 0 : 1;
}
"""

CPP_VECTOR_FPU = r"""
#include <cstdint>
#include <cstdio>
#include <fstream>
#include <iostream>
#include <sstream>
#include <string>
#include "VDitDahA1VectorFpu.h"
#include "verilated.h"

int main(int argc, char** argv) {
  Verilated::commandArgs(argc, argv);
  if (argc < 2) { std::cerr << "usage: tb vectors.txt\n"; return 2; }
  std::ifstream fin(argv[1]);
  VDitDahA1VectorFpu dut;
  auto tick = [&]() {
    dut.clock = 0; dut.eval();
    dut.clock = 1; dut.eval();
  };
  dut.reset = 1; dut.flush = 0; dut.req_valid = 0; dut.resp_ready = 1;
  for (int i = 0; i < 4; ++i) tick();
  dut.reset = 0; tick();

  std::string line;
  uint64_t total = 0, mismatches = 0, timing_err = 0;
  while (std::getline(fin, line)) {
    if (line.empty()) continue;
    uint32_t op, sew, frm, wid, nar, masked, mask, eact, bm, bmhi, exp_mres, exp_fl, exp_lat;
    uint64_t vs1, vs2, vs2hi, vd, exp_lo, exp_hi;
    std::string tag;
    std::istringstream iss(line);
    iss >> std::hex >> op >> sew >> frm >> wid >> nar >> masked
        >> vs1 >> vs2 >> vs2hi >> vd >> mask >> eact >> bm >> bmhi
        >> exp_lo >> exp_hi >> exp_mres >> exp_fl >> exp_lat >> tag;
    int guard = 0;
    while (!dut.req_ready && guard < 200) { tick(); ++guard; }
    dut.req_valid = 1;
    dut.req_bits_tag = total & 0xF;
    dut.req_bits_op = op;
    dut.req_bits_sew = sew;
    dut.req_bits_frm = frm;
    dut.req_bits_widening = wid;
    dut.req_bits_narrowing = nar;
    dut.req_bits_masked = masked;
    dut.req_bits_vs1 = vs1;
    dut.req_bits_vs2 = vs2;
    dut.req_bits_vs2Hi = vs2hi;
    dut.req_bits_vd = vd;
    dut.req_bits_mask = mask;
    dut.req_bits_elemActive = eact;
    dut.req_bits_byteMask = bm;
    dut.req_bits_byteMaskHi = bmhi;
    tick();
    dut.req_valid = 0;
    uint32_t lat = 1;
    while (!dut.resp_valid && lat < 100) { tick(); ++lat; }
    if (!dut.resp_valid) {
      std::printf("TIMEOUT tag=%s op=%u sew=%u\n", tag.c_str(), op, sew);
      ++mismatches;
    } else {
      bool cmp_op = (op >= 25 && op <= 30);
      bool ok = (dut.resp_bits_fflags == exp_fl) &&
                (cmp_op ? (dut.resp_bits_maskResult == exp_mres)
                        : (dut.resp_bits_result == exp_lo && dut.resp_bits_resultHi == exp_hi));
      if (!ok) {
        if (mismatches < 25) {
          std::printf("MISMATCH tag=%s op=%u sew=%u frm=%u got=(%016llx,%016llx,m=%x,fl=%02x) exp=(%016llx,%016llx,m=%x,fl=%02x)\n",
            tag.c_str(), op, sew, frm,
            (unsigned long long)dut.resp_bits_result, (unsigned long long)dut.resp_bits_resultHi,
            dut.resp_bits_maskResult, dut.resp_bits_fflags,
            (unsigned long long)exp_lo, (unsigned long long)exp_hi, exp_mres, exp_fl);
        }
        ++mismatches;
      }
      if (lat != exp_lat) {
        if (timing_err < 10) {
          std::printf("TIMING_MISMATCH tag=%s op=%u sew=%u got_lat=%u exp_lat=%u\n",
            tag.c_str(), op, sew, lat, exp_lat);
        }
        ++timing_err;
      }
    }
    tick();
    ++total;
  }
  std::printf("VECTOR_FPU total=%llu mismatches=%llu timing_err=%llu\n",
    (unsigned long long)total, (unsigned long long)mismatches, (unsigned long long)timing_err);
  return (mismatches == 0 && timing_err == 0) ? 0 : 1;
}
"""

CPP_CORE_E2E = r"""
#include <cstdint>
#include <cstdio>
#include <cstring>
#include <fstream>
#include <iostream>
#include <sstream>
#include <string>
#include <vector>
#include "VDitDahA1.h"
#include "verilated.h"

int main(int argc, char** argv) {
  Verilated::commandArgs(argc, argv);
  if (argc < 3) { std::cerr << "usage: tb mem.bin expected.txt\n"; return 2; }
  std::vector<uint8_t> mem(65536, 0);
  {
    std::ifstream fm(argv[1], std::ios::binary);
    fm.read(reinterpret_cast<char*>(mem.data()), mem.size());
  }
  VDitDahA1 dut;
  auto step = [&]() {
    dut.clock_clock = 0; dut.eval();
    dut.clock_clock = 1; dut.eval();
  };

  dut.reset_reset = 1;
  dut.axi_aw_ready = 1; dut.axi_w_ready = 1; dut.axi_ar_ready = 1;
  dut.axi_b_valid = 0; dut.axi_b_bits_resp = 0; dut.axi_b_bits_id = 0;
  dut.axi_r_valid = 0; dut.axi_r_bits_resp = 0; dut.axi_r_bits_id = 0; dut.axi_r_bits_last = 0;
  for (int i = 0; i < 4; ++i) step();
  dut.reset_reset = 0;

  bool r_active = false, w_addr_done = false, w_data_done = false, b_pend = false;
  uint64_t r_addr = 0, w_addr = 0;
  uint8_t r_len = 0, r_cnt = 0, r_id = 0, w_id = 0;
  struct WBeat { uint32_t data[4]; uint16_t strb; };
  std::vector<WBeat> w_buf;
  uint64_t cycles = 0;
  const uint64_t MAX_CYCLES = 200000;

  while (cycles < MAX_CYCLES) {
    dut.axi_ar_ready = !r_active;
    dut.axi_aw_ready = !w_addr_done && !b_pend;
    dut.axi_w_ready = !w_data_done && !b_pend;
    dut.axi_b_valid = b_pend;
    dut.axi_b_bits_id = w_id;
    dut.axi_b_bits_resp = 0;
    dut.axi_r_valid = r_active;
    dut.axi_r_bits_id = r_id;
    dut.axi_r_bits_resp = 0;
    dut.axi_r_bits_last = r_active && (r_cnt == r_len);
    if (r_active) {
      uint64_t beat_addr = (r_addr & ~15ULL) + 16ULL * r_cnt;
      for (int w = 0; w < 4; ++w) {
        uint32_t word = 0;
        if (beat_addr + 4 * w + 4 <= mem.size()) {
          std::memcpy(&word, &mem[beat_addr + 4 * w], 4);
        }
        dut.axi_r_bits_data[w] = word;
      }
    }
    dut.clock_clock = 0; dut.eval();
    bool ar_fire = dut.axi_ar_valid && dut.axi_ar_ready;
    bool r_fire = dut.axi_r_valid && dut.axi_r_ready;
    bool aw_fire = dut.axi_aw_valid && dut.axi_aw_ready;
    bool w_fire = dut.axi_w_valid && dut.axi_w_ready;
    bool b_fire = dut.axi_b_valid && dut.axi_b_ready;
    uint64_t aw_a = dut.axi_aw_bits_addr;
    uint8_t aw_i = dut.axi_aw_bits_id;
    uint64_t ar_a = dut.axi_ar_bits_addr;
    uint8_t ar_l = dut.axi_ar_bits_len;
    uint8_t ar_i = dut.axi_ar_bits_id;
    uint16_t w_strb = dut.axi_w_bits_strb;
    uint32_t w_data[4];
    for (int w = 0; w < 4; ++w) w_data[w] = dut.axi_w_bits_data[w];
    bool w_last = dut.axi_w_bits_last;

    dut.clock_clock = 1; dut.eval();
    ++cycles;

    if (r_fire) {
      if (r_cnt == r_len) r_active = false;
      else ++r_cnt;
    }
    if (ar_fire) {
      r_active = true; r_addr = ar_a; r_len = ar_l; r_cnt = 0; r_id = ar_i;
    }
    if (b_fire) b_pend = false;
    if (aw_fire) {
      w_addr_done = true; w_addr = aw_a; w_id = aw_i;
    }
    if (w_fire) {
      WBeat wb;
      for (int w = 0; w < 4; ++w) wb.data[w] = w_data[w];
      wb.strb = w_strb;
      w_buf.push_back(wb);
      if (w_last) w_data_done = true;
    }
    if (w_addr_done && w_data_done) {
      uint64_t base = w_addr & ~15ULL;
      for (const auto& wb : w_buf) {
        for (int b = 0; b < 16; ++b) {
          if (((wb.strb >> b) & 1) && (base + b < mem.size())) {
            mem[base + b] = (wb.data[b / 4] >> (8 * (b % 4))) & 0xFF;
          }
        }
        base += 16;
      }
      w_buf.clear();
      w_addr_done = false;
      w_data_done = false;
      b_pend = true;
    }
    uint64_t halt_flag = 0;
    std::memcpy(&halt_flag, &mem[0x4708], 8);
    if (halt_flag == 1) break;
  }

  uint64_t done_magic = 0;
  std::memcpy(&done_magic, &mem[0x4700], 8);
  if (done_magic != 0xCAFEBABE12345678ULL) {
    std::printf("CORE_E2E_TIMEOUT cycles=%llu magic=%016llx\n",
      (unsigned long long)cycles, (unsigned long long)done_magic);
    return 1;
  }

  std::ifstream fe(argv[2]);
  std::string line;
  uint64_t checked = 0, mismatches = 0;
  while (std::getline(fe, line)) {
    if (line.empty()) continue;
    uint64_t addr, exp_val;
    std::string label;
    std::istringstream iss(line);
    iss >> std::hex >> addr >> exp_val >> label;
    uint64_t got = 0;
    std::memcpy(&got, &mem[addr], 8);
    if (got != exp_val) {
      std::printf("CORE_MISMATCH %s addr=%04llx got=%016llx exp=%016llx\n",
        label.c_str(), (unsigned long long)addr, (unsigned long long)got, (unsigned long long)exp_val);
      ++mismatches;
    }
    ++checked;
  }
  std::printf("CORE_E2E cycles=%llu checked=%llu mismatches=%llu\n",
    (unsigned long long)cycles, (unsigned long long)checked, (unsigned long long)mismatches);
  return mismatches == 0 ? 0 : 1;
}
"""


def run_remote_suite(args, sys_rtl: Path, vfp_formal_rtl: Path) -> dict:
    host = args.remote_host
    rdir = args.remote_dir
    if not host or not rdir:
        raise SystemExit("Pass --remote-host and --remote-dir (or set DITDAH_REMOTE_HOST/DITDAH_REMOTE_DIR)")

    with tempfile.TemporaryDirectory(prefix="ditdah-fp16-bf16-stage-", dir=args.scratch_dir) as tmp:
        stage = Path(tmp)
        (stage / "rtl_sys").mkdir()
        (stage / "rtl_vfp").mkdir()
        for f in sys_rtl.glob("*.sv"):
            (stage / "rtl_sys" / f.name).write_bytes(f.read_bytes())
        for f in vfp_formal_rtl.glob("*.sv"):
            (stage / "rtl_vfp" / f.name).write_bytes(f.read_bytes())
        (stage / "rtl_vfp" / "formal").mkdir()
        for f in (vfp_formal_rtl / "formal").glob("*"):
            if f.is_file():
                (stage / "rtl_vfp" / "formal" / f.name).write_bytes(f.read_bytes())

        # Write test vectors & C++ testbenches
        scalar_vecs = build_scalar_fpu_vectors()
        with (stage / "scalar_vecs.txt").open("w") as fp:
            for insn, a, b, c, rm, ev, ef, tag in scalar_vecs:
                fp.write(f"{insn:08x} {a:016x} {b:016x} {c:016x} {rm:x} {ev:016x} {ef:x} {tag}\n")

        vector_vecs = build_vector_fpu_vectors()
        with (stage / "vector_vecs.txt").open("w") as fp:
            for row in vector_vecs:
                (op, sew, frm, wid, nar, masked, vs1, vs2, vs2hi, vd, mask, eact, bm, bmhi,
                 elo, ehi, emres, efl, elat, tag) = row
                fp.write(
                    f"{op:x} {sew:x} {frm:x} {wid:x} {nar:x} {masked:x} "
                    f"{vs1:016x} {vs2:016x} {vs2hi:016x} {vd:016x} "
                    f"{mask:x} {eact:x} {bm:x} {bmhi:x} "
                    f"{elo:016x} {ehi:016x} {emres:x} {efl:x} {elat:x} {tag}\n"
                )

        mem_img, exp_qwords = build_core_e2e_program()
        (stage / "core_mem.bin").write_bytes(mem_img)
        with (stage / "core_expected.txt").open("w") as fp:
            for addr, val, label in exp_qwords:
                fp.write(f"{addr:x} {val:016x} {label}\n")

        (stage / "tb_scalar_fpu.cpp").write_text(CPP_SCALAR_FPU)
        (stage / "tb_vector_fpu.cpp").write_text(CPP_VECTOR_FPU)
        (stage / "tb_core_e2e.cpp").write_text(CPP_CORE_E2E)

        # Formal sync-reset helper and SBY configs for DitDahA1VectorFp Formal-layer proofs
        sync_reset_sv = """module ditdah_formal_sync_reset(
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
bind DitDahA1VectorFp ditdah_formal_sync_reset u_ditdah_formal_sync_reset (.clock(clock), .reset(reset));
"""
        (stage / "ditdah_formal_sync_reset.sv").write_text(sync_reset_sv)

        sby_bmc = """[options]
mode bmc
depth 36
vcd off

[engines]
smtbmc @SOLVER@

[script]
plugin -i slang
read_slang --top DitDahA1VectorFp -I . DitDahA1FloatLibrary.sv DitDahA1VectorFpu.sv DitDahA1VectorFp.sv DitDahA1VectorFp_Formal_Safety.sv layers-DitDahA1VectorFp-Formal-Safety.sv ditdah_formal_sync_reset.sv
prep -top DitDahA1VectorFp
chformal -cover -remove

[files]
rtl_vfp/DitDahA1FloatLibrary.sv
rtl_vfp/DitDahA1VectorFpu.sv
rtl_vfp/DitDahA1VectorFp.sv
rtl_vfp/formal/DitDahA1VectorFp_Formal_Safety.sv
rtl_vfp/formal/layers-DitDahA1VectorFp-Formal-Safety.sv
rtl_vfp/formal/layers-DitDahA1VectorFp-Formal.sv
ditdah_formal_sync_reset.sv
"""
        (stage / "vfp_zvkt_bmc.sby").write_text(sby_bmc)

        sby_cover = """[options]
mode cover
depth 12
vcd off

[engines]
smtbmc @SOLVER@

[script]
plugin -i slang
read_slang --top DitDahA1VectorFp -I . DitDahA1FloatLibrary.sv DitDahA1VectorFpu.sv DitDahA1VectorFp.sv DitDahA1VectorFp_Formal_Cover.sv layers-DitDahA1VectorFp-Formal-Cover.sv ditdah_formal_sync_reset.sv
prep -top DitDahA1VectorFp

[files]
rtl_vfp/DitDahA1FloatLibrary.sv
rtl_vfp/DitDahA1VectorFpu.sv
rtl_vfp/DitDahA1VectorFp.sv
rtl_vfp/formal/DitDahA1VectorFp_Formal_Cover.sv
rtl_vfp/formal/layers-DitDahA1VectorFp-Formal-Cover.sv
rtl_vfp/formal/layers-DitDahA1VectorFp-Formal.sv
ditdah_formal_sync_reset.sv
"""
        (stage / "vfp_zvkt_cover.sby").write_text(sby_cover)

        if args.mem_guard and Path(args.mem_guard).is_file():
            (stage / "mem_guard.py").write_bytes(Path(args.mem_guard).read_bytes())

        mod_cmd = f"module load {shlex.quote(args.remote_gcc_module)}" if args.remote_gcc_module else "true"
        ldflags = f'-LDFLAGS "-Wl,-rpath,{args.remote_rpath}"' if args.remote_rpath else ""
        guard_prefix = (
            "python3 mem_guard.py --max-rss-gb 32 --min-avail-gb 64 --max-swap-gb 8 -- "
            if (stage / "mem_guard.py").is_file() else ""
        )

        stages = set(s.strip() for s in args.stages.split(",") if s.strip())
        # Remote runner script using literal remote directory path in cleanup trap
        parts = [
            "#!/usr/bin/env bash",
            "set -euo pipefail",
            f'trap "rm -rf {rdir}" EXIT',
            f"cd {rdir}",
            mod_cmd,
        ]
        if "1" in stages:
            parts.append(f"""
echo "=== [1/5] Scalar DitDahA1Fpu (Zfh + Zfbfmin + Zfa) ==="
{guard_prefix}verilator --cc --exe --build -j 8 --build-jobs 8 --x-assign fast --x-initial fast --noassert -O1 -CFLAGS -O1 -Wno-fatal -Wno-WIDTHTRUNC -Wno-WIDTHEXPAND {ldflags} \\
  -GFLEN=64 -GZFA=1 -GZFHMIN=1 -GZFH=1 -GZFBFMIN=1 \\
  --top-module DitDahA1Fpu --Mdir obj_sfpu \\
  rtl_sys/DitDahA1FloatLibrary.sv rtl_sys/DitDahA1Fpu.sv tb_scalar_fpu.cpp
{guard_prefix}./obj_sfpu/VDitDahA1Fpu scalar_vecs.txt
""")
        if "2" in stages:
            parts.append(f"""
echo "=== [2/5] Vector DitDahA1VectorFpu (Zvfh + Zvfbfmin + Zvfbfwma + Zvkt) ==="
{guard_prefix}verilator --cc --exe --build -j 8 --build-jobs 8 --x-assign fast --x-initial fast --noassert -O1 -CFLAGS -O1 -Wno-fatal -Wno-WIDTHTRUNC -Wno-WIDTHEXPAND {ldflags} \\
  -GZVFHMIN=1 -GZVFH=1 -GZVFBFMIN=1 -GZVFBFWMA=1 \\
  --top-module DitDahA1VectorFpu --Mdir obj_vfpu \\
  rtl_sys/DitDahA1FloatLibrary.sv rtl_sys/DitDahA1VectorFpu.sv tb_vector_fpu.cpp
{guard_prefix}./obj_vfpu/VDitDahA1VectorFpu vector_vecs.txt
""")
        if "3" in stages:
            parts.append(f"""
echo "=== [3/5] Full-Core DitDahA1 E2E (Zbc + Zfh + Zfbfmin + Zvfh + Zvfbfmin + Zvfbfwma) ==="
{guard_prefix}verilator --cc --exe --build -j 16 --build-jobs 16 --x-assign fast --x-initial fast --noassert -O1 -CFLAGS -O1 -Wno-fatal -Wno-WIDTHTRUNC -Wno-WIDTHEXPAND {ldflags} \\
  --top-module DitDahA1 --Mdir obj_core \\
  rtl_sys/*.sv tb_core_e2e.cpp
{guard_prefix}./obj_core/VDitDahA1 core_mem.bin core_expected.txt
""")
        if "4" in stages:
            parts.append(f"""
echo "=== [4/5] Yosys Logic Depth Audit (2-input gates <= 40, LUT6 <= 11) ==="
for mod_spec in "DitDahA1Int8ToFp16:rtl_sys/DitDahA1FloatLibrary.sv rtl_sys/DitDahA1VectorFpu.sv:" \\
                "DitDahA1Fp16ToInt8:rtl_sys/DitDahA1FloatLibrary.sv rtl_sys/DitDahA1VectorFpu.sv:" \\
                "DitDahA1Bf16ToRec32:rtl_sys/DitDahA1FloatLibrary.sv rtl_sys/DitDahA1VectorFpu.sv:" \\
                "DitDahA1Fp32ToBf16:rtl_sys/DitDahA1FloatLibrary.sv rtl_sys/DitDahA1VectorFpu.sv:" \\
                "DitDahA1FpEncode:rtl_sys/DitDahA1FloatLibrary.sv rtl_sys/DitDahA1VectorFpu.sv:chparam -set E 5 -set S 11 DitDahA1FpEncode;" \\
                "DitDahA1VectorFmaPipe:rtl_sys/DitDahA1FloatLibrary.sv rtl_sys/DitDahA1VectorFpu.sv:chparam -set E 5 -set S 11 DitDahA1VectorFmaPipe;" \\
                "DitDahA1FpDivSqrt:rtl_sys/DitDahA1FloatLibrary.sv rtl_sys/DitDahA1VectorFpu.sv:chparam -set E 5 -set S 11 DitDahA1FpDivSqrt;" \\
                "DitDahA1VectorElemMisc:rtl_sys/DitDahA1FloatLibrary.sv rtl_sys/DitDahA1VectorFpu.sv:chparam -set W 16 DitDahA1VectorElemMisc;" \\
                "DitDahA1FpConvertElement:rtl_sys/DitDahA1FloatLibrary.sv rtl_sys/DitDahA1VectorFpu.sv:chparam -set IW 16 -set OW 16 DitDahA1FpConvertElement;" \\
                "DitDahA1FpToInt:rtl_sys/DitDahA1FloatLibrary.sv rtl_sys/DitDahA1VectorFpu.sv:chparam -set E 5 -set S 11 -set W 32 DitDahA1FpToInt;" \\
                "DitDahA1Decode:rtl_sys/DitDahA1Decode.sv:"; do
  IFS=':' read -r mod srcs chp <<< "$mod_spec"
  echo "--- Yosys depth: $mod ---"
  {guard_prefix}yosys -p "read_verilog -sv $srcs; $chp synth -top $mod -flatten -noabc; write_rtlil ${{mod}}.il" >/dev/null
  {guard_prefix}yosys -p "read_rtlil ${{mod}}.il; abc -g AND,NAND,OR,NOR,XOR,XNOR; clean; ltp -noff" | grep -E "Longest topological path"
  {guard_prefix}yosys -p "read_rtlil ${{mod}}.il; abc -lut 6; clean; ltp -noff" | grep -E "Longest topological path"
done
""")
        if "5" in stages:
            parts.append(f"""
echo "=== [5/5] SBY Formal-Layer Proof (DitDahA1VectorFp Zvkt timing-invariance) ==="
SOLVER=$(command -v bitwuzla >/dev/null 2>&1 && echo bitwuzla || (command -v yices >/dev/null 2>&1 && echo yices || echo z3))
echo "Selected SMT solver: $SOLVER"
sed -i "s/@SOLVER@/$SOLVER/g" vfp_zvkt_bmc.sby vfp_zvkt_cover.sby
{guard_prefix}sby -f vfp_zvkt_bmc.sby
{guard_prefix}sby -f vfp_zvkt_cover.sby
""")
        remote_script = "\n".join(parts) + "\n"
        (stage / "run_remote.sh").write_text(remote_script)
        (stage / "run_remote.sh").chmod(0o755)

        subprocess.run(["ssh", "-o", "BatchMode=yes", host, f"mkdir -p {shlex.quote(rdir)}"], check=True)
        subprocess.run(["rsync", "-az", "--delete", f"{stage}/", f"{host}:{rdir}/"], check=True)
        proc = subprocess.run(
            ["ssh", "-o", "BatchMode=yes", host, f"bash {shlex.quote(rdir)}/run_remote.sh"],
            text=True,
            capture_output=True,
        )
        print(proc.stdout)
        if proc.stderr:
            print(proc.stderr, file=sys.stderr)
        if proc.returncode != 0:
            raise SystemExit(proc.returncode)

        # Parse logic depths and assert bounds (<= 40 2-input gates, <= 11 LUT6)
        depths = re.findall(r"Longest topological path in (\S+) \(length=(\d+)\)", proc.stdout)
        parsed = {}
        for mod, length_s in depths:
            parsed.setdefault(mod, []).append(int(length_s))
        summary = {"scalar_vectors": len(scalar_vecs), "vector_vectors": len(vector_vecs), "core_checks": len(exp_qwords), "depths": parsed}
        print("SUMMARY:", json.dumps(summary, indent=2))
        for mod, vals in parsed.items():
            if len(vals) >= 2:
                gates, luts = vals[0], vals[1]
                if gates > 40 or luts > 11:
                    raise SystemExit(f"Logic depth violation in {mod}: gates={gates} (limit 40), lut6={luts} (limit 11)")
        return summary


def main():
    parser = argparse.ArgumentParser(description="Verify scalar Zbc/Zfh/Zfbfmin and vector Zvfh/Zvfbfmin/Zvfbfwma.")
    parser.add_argument("--sys-rtl", type=Path, required=True, help="Directory with elaborated DitDahA1 RTL")
    parser.add_argument("--vfp-formal-rtl", type=Path, required=True, help="Directory with elaborated DitDahA1VectorFp formal-layer RTL")
    parser.add_argument("--remote-host", default=os.environ.get("DITDAH_REMOTE_HOST", ""))
    parser.add_argument("--remote-dir", default=os.environ.get("DITDAH_REMOTE_DIR", ""))
    parser.add_argument("--remote-gcc-module", default=os.environ.get("DITDAH_REMOTE_GCC_MODULE", ""))
    parser.add_argument("--remote-rpath", default=os.environ.get("DITDAH_REMOTE_RPATH", ""))
    parser.add_argument("--mem-guard", default=os.environ.get("DITDAH_MEM_GUARD", ""))
    parser.add_argument("--scratch-dir", default=os.environ.get("DITDAH_SCRATCH_DIR", None))
    parser.add_argument("--stages", default="1,2,3,4,5", help="Comma-separated stages to run (1..5)")
    args = parser.parse_args()
    run_remote_suite(args, args.sys_rtl.resolve(), args.vfp_formal_rtl.resolve())


if __name__ == "__main__":
    main()
