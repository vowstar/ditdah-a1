// SPDX-FileCopyrightText: 2026 Huang Rui <vowstar@gmail.com>
// SPDX-License-Identifier: MIT
#pragma once

#include <array>
#include <cstdint>
#include <stdexcept>

namespace fpu_golden {

using u128 = unsigned __int128;

constexpr uint8_t FLAG_NX = 0x01;
constexpr uint8_t FLAG_UF = 0x02;
constexpr uint8_t FLAG_OF = 0x04;
constexpr uint8_t FLAG_DZ = 0x08;
constexpr uint8_t FLAG_NV = 0x10;

constexpr uint8_t RM_RNE = 0;
constexpr uint8_t RM_RTZ = 1;
constexpr uint8_t RM_RDN = 2;
constexpr uint8_t RM_RUP = 3;
constexpr uint8_t RM_RMM = 4;
constexpr uint8_t RM_ROD = 6;

struct Format {
    int e;  // exponent bits
    int p;  // significand bits (including implicit leading 1)
    int w() const { return e + p; }
    int f() const { return p - 1; }
    int bias() const { return (1 << (e - 1)) - 1; }
    int emin() const { return 1 - bias(); }
    int emax() const { return bias(); }
    uint64_t mask() const { return w() == 64 ? ~UINT64_C(0) : ((UINT64_C(1) << w()) - 1); }
    uint64_t sign_bit() const { return UINT64_C(1) << (w() - 1); }
    uint64_t exp_mask() const { return (UINT64_C(1) << e) - 1; }
    uint64_t frac_mask() const { return (UINT64_C(1) << f()) - 1; }
    uint64_t qnan() const { return (exp_mask() << f()) | (UINT64_C(1) << (f() - 1)); }
    uint64_t inf(int sign) const { return (uint64_t(sign) << (w() - 1)) | (exp_mask() << f()); }
    uint64_t max_finite(int sign) const {
        return (uint64_t(sign) << (w() - 1)) | ((exp_mask() - 1) << f()) | frac_mask();
    }
    uint64_t zero(int sign) const { return uint64_t(sign) << (w() - 1); }
    uint64_t one() const { return uint64_t(bias()) << f(); }
};

constexpr Format FMT_FP16{5, 11};
constexpr Format FMT_BF16{8, 8};
constexpr Format FMT_FP32{8, 24};
constexpr Format FMT_FP64{11, 53};

inline const Format &format_of_width(int w) {
    if (w == 16) return FMT_FP16;
    if (w == 32) return FMT_FP32;
    return FMT_FP64;
}

// ---------------------------------------------------------------------------
// Exact 256-bit unsigned arithmetic for exact FMA / alignment
// ---------------------------------------------------------------------------

struct U256 {
    uint64_t w[4] = {0, 0, 0, 0};

    static U256 from_u64(uint64_t v) { return {{v, 0, 0, 0}}; }
    static U256 from_u128(u128 v) { return {{uint64_t(v), uint64_t(v >> 64), 0, 0}}; }

    bool is_zero() const { return (w[0] | w[1] | w[2] | w[3]) == 0; }
    int bit_length() const {
        for (int i = 3; i >= 0; --i) {
            if (w[i]) return i * 64 + (64 - __builtin_clzll(w[i]));
        }
        return 0;
    }
    bool get_bit(int pos) const {
        if (pos < 0 || pos >= 256) return false;
        return (w[pos / 64] >> (pos % 64)) & 1;
    }
    void set_bit(int pos) {
        if (pos >= 0 && pos < 256) w[pos / 64] |= UINT64_C(1) << (pos % 64);
    }

    static int cmp(const U256 &a, const U256 &b) {
        for (int i = 3; i >= 0; --i) {
            if (a.w[i] != b.w[i]) return a.w[i] < b.w[i] ? -1 : 1;
        }
        return 0;
    }
    static U256 add(const U256 &a, const U256 &b) {
        U256 r;
        u128 carry = 0;
        for (int i = 0; i < 4; ++i) {
            u128 s = u128(a.w[i]) + b.w[i] + carry;
            r.w[i] = uint64_t(s);
            carry = s >> 64;
        }
        return r;
    }
    static U256 sub(const U256 &a, const U256 &b) {
        U256 r;
        u128 borrow = 0;
        for (int i = 0; i < 4; ++i) {
            u128 bi = u128(b.w[i]) + borrow;
            if (a.w[i] >= bi) {
                r.w[i] = uint64_t(a.w[i] - bi);
                borrow = 0;
            } else {
                r.w[i] = uint64_t((u128(1) << 64) + a.w[i] - bi);
                borrow = 1;
            }
        }
        return r;
    }
    static U256 shl(const U256 &a, int s) {
        if (s <= 0) return a;
        if (s >= 256) return {};
        U256 r;
        int ws = s / 64, bs = s % 64;
        for (int i = 3; i >= ws; --i) {
            uint64_t hi = a.w[i - ws] << bs;
            uint64_t lo = (bs && i > ws) ? (a.w[i - ws - 1] >> (64 - bs)) : 0;
            r.w[i] = hi | lo;
        }
        return r;
    }
    // Right shift by s bits, folding any shifted-out 1-bits into bit 0.
    static U256 shr_sticky(const U256 &a, int s) {
        if (s <= 0) return a;
        if (s >= 256) return a.is_zero() ? U256{} : U256::from_u64(1);
        U256 r;
        int ws = s / 64, bs = s % 64;
        bool sticky = false;
        for (int i = 0; i < ws; ++i) {
            if (a.w[i]) sticky = true;
        }
        if (bs && (a.w[ws] & ((UINT64_C(1) << bs) - 1))) sticky = true;
        for (int i = 0; i + ws < 4; ++i) {
            uint64_t lo = a.w[i + ws] >> bs;
            uint64_t hi = (bs && i + ws + 1 < 4) ? (a.w[i + ws + 1] << (64 - bs)) : 0;
            r.w[i] = lo | hi;
        }
        if (sticky) r.w[0] |= 1;
        return r;
    }
};

// Exact integer square root of a 128-bit unsigned integer: r*r <= n < (r+1)*(r+1).
inline uint64_t isqrt128(__uint128_t n) {
    if (n == 0) return 0;
    uint64_t r = 0;
    for (int bit = 63; bit >= 0; --bit) {
        uint64_t cand = r | (UINT64_C(1) << bit);
        if (__uint128_t(cand) * cand <= n) r = cand;
    }
    return r;
}

// ---------------------------------------------------------------------------
// Unpacked IEEE-754 representation & exact rounding (tininess after rounding)
// ---------------------------------------------------------------------------

enum class Kind { Zero, Finite, Inf, QNaN, SNaN };

struct Unpacked {
    Kind kind;
    int sign;
    int exp;       // unbiased exponent such that value = (-1)^sign * sig * 2^(exp - (p-1))
    uint64_t sig;  // normalized p-bit significand (MSB at bit p-1)
};

inline Unpacked unpack(const Format &fmt, uint64_t bits) {
    int sign = int((bits >> (fmt.w() - 1)) & 1);
    uint64_t exp_field = (bits >> fmt.f()) & fmt.exp_mask();
    uint64_t frac = bits & fmt.frac_mask();
    if (exp_field == fmt.exp_mask()) {
        if (frac == 0) return {Kind::Inf, sign, 0, 0};
        bool is_qnan = ((frac >> (fmt.f() - 1)) & 1) != 0;
        return {is_qnan ? Kind::QNaN : Kind::SNaN, sign, 0, frac};
    }
    if (exp_field == 0) {
        if (frac == 0) return {Kind::Zero, sign, 0, 0};
        int lz = fmt.f() - (64 - __builtin_clzll(frac));
        uint64_t norm_sig = frac << (lz + 1);
        int exp = fmt.emin() - (lz + 1);
        return {Kind::Finite, sign, exp, norm_sig};
    }
    return {Kind::Finite, sign, int(exp_field) - fmt.bias(), (UINT64_C(1) << fmt.f()) | frac};
}

struct FpRes {
    uint64_t val;
    uint8_t flags;
};

inline bool round_inc(uint8_t rm, int sign, bool lsb, bool guard, bool sticky) {
    switch (rm) {
        case RM_RNE: return guard && (sticky || lsb);
        case RM_RTZ: return false;
        case RM_RDN: return (guard || sticky) && (sign == 1);
        case RM_RUP: return (guard || sticky) && (sign == 0);
        case RM_RMM: return guard;
        case RM_ROD: return false;
        default: return false;
    }
}

// Round an exact positive magnitude represented by (sign, exp, sig_p2),
// where sig_p2 has its leading 1 at bit (fmt.p + 1), bit 1 is guard, bit 0 is sticky,
// and real value = (-1)^sign * (sig_p2 / 2^(fmt.p + 1)) * 2^exp.
inline FpRes round_normalized(const Format &fmt, int sign, int exp, uint64_t sig_p2, uint8_t rm) {
    const int p = fmt.p;
    const int f = fmt.f();

    // 1. Unbounded-exponent rounding to check tininess after rounding (RISC-V spec).
    bool u_lsb = (sig_p2 >> 2) & 1;
    bool u_g = (sig_p2 >> 1) & 1;
    bool u_s = sig_p2 & 1;
    bool u_inexact = u_g || u_s;
    uint64_t u_q = (sig_p2 >> 2) + (round_inc(rm, sign, u_lsb, u_g, u_s) ? 1 : 0);
    if (rm == RM_ROD && u_inexact) u_q |= 1;
    int u_exp = exp;
    if (u_q == (UINT64_C(1) << p)) {
        u_q >>= 1;
        ++u_exp;
    }
    bool tiny_after = u_exp < fmt.emin();

    // 2. Normal range.
    if (exp >= fmt.emin()) {
        if (u_exp > fmt.emax()) {
            bool ovf_inf = (rm == RM_RNE) || (rm == RM_RMM) ||
                           (rm == RM_RDN && sign == 1) || (rm == RM_RUP && sign == 0);
            return {ovf_inf ? fmt.inf(sign) : fmt.max_finite(sign), uint8_t(FLAG_OF | FLAG_NX)};
        }
        uint64_t bits = (uint64_t(sign) << (fmt.w() - 1)) |
                        (uint64_t(u_exp + fmt.bias()) << f) | (u_q & fmt.frac_mask());
        uint8_t flags = (u_inexact ? FLAG_NX : 0) | ((tiny_after && u_inexact) ? FLAG_UF : 0);
        return {bits, flags};
    }

    // 3. Subnormal range: right-shift by (emin - exp) with sticky.
    int shift = fmt.emin() - exp;
    uint64_t sub_sig = 0;
    if (shift >= 64) {
        sub_sig = sig_p2 ? 1 : 0;
    } else {
        uint64_t lost = sig_p2 & ((UINT64_C(1) << shift) - 1);
        sub_sig = (sig_p2 >> shift) | (lost ? 1 : 0);
    }
    bool s_lsb = (sub_sig >> 2) & 1;
    bool s_g = (sub_sig >> 1) & 1;
    bool s_s = sub_sig & 1;
    bool inexact = s_g || s_s;
    uint64_t q = (sub_sig >> 2) + (round_inc(rm, sign, s_lsb, s_g, s_s) ? 1 : 0);
    if (rm == RM_ROD && inexact) q |= 1;

    uint8_t flags = (inexact ? FLAG_NX : 0) | ((tiny_after && inexact) ? FLAG_UF : 0);
    if (q == 0) {
        return {fmt.zero(sign), flags};
    }
    if (q == (UINT64_C(1) << f)) {
        return {(uint64_t(sign) << (fmt.w() - 1)) | (UINT64_C(1) << f), flags};
    }
    return {(uint64_t(sign) << (fmt.w() - 1)) | (q & fmt.frac_mask()), flags};
}

// Normalize a nonzero U256 magnitude with binary point such that value = mag * 2^exp_lsb
// and round to fmt.
inline FpRes round_u256(const Format &fmt, int sign, const U256 &mag, int exp_lsb, uint8_t rm) {
    int bl = mag.bit_length();
    int exp = exp_lsb + bl - 1;
    int target = fmt.p + 2;
    uint64_t sig_p2 = 0;
    if (bl <= target) {
        U256 s = U256::shl(mag, target - bl);
        sig_p2 = s.w[0];
    } else {
        U256 s = U256::shr_sticky(mag, bl - target);
        sig_p2 = s.w[0];
    }
    return round_normalized(fmt, sign, exp, sig_p2, rm);
}

// ---------------------------------------------------------------------------
// Core IEEE-754 operations
// ---------------------------------------------------------------------------

// Exact FMA on already-unpacked operands (supports widened inputs preserving sNaN).
inline FpRes fp_fma_unpacked(const Format &fmt, const Unpacked &a, const Unpacked &b,
                             const Unpacked &c, bool neg_prod, bool neg_c, uint8_t rm) {
    int ps = a.sign ^ b.sign ^ (neg_prod ? 1 : 0);
    int cs = c.sign ^ (neg_c ? 1 : 0);
    bool snan = (a.kind == Kind::SNaN) || (b.kind == Kind::SNaN) || (c.kind == Kind::SNaN);
    bool any_nan = snan || (a.kind == Kind::QNaN) || (b.kind == Kind::QNaN) || (c.kind == Kind::QNaN);
    bool inf_zero = (a.kind == Kind::Inf && b.kind == Kind::Zero) ||
                    (a.kind == Kind::Zero && b.kind == Kind::Inf);
    if (any_nan || inf_zero) {
        return {fmt.qnan(), uint8_t((snan || inf_zero) ? FLAG_NV : 0)};
    }
    bool inf_prod = (a.kind == Kind::Inf) || (b.kind == Kind::Inf);
    if (inf_prod && c.kind == Kind::Inf) {
        if (ps != cs) return {fmt.qnan(), FLAG_NV};
        return {fmt.inf(ps), 0};
    }
    if (inf_prod) return {fmt.inf(ps), 0};
    if (c.kind == Kind::Inf) return {fmt.inf(cs), 0};

    bool prod_zero = (a.kind == Kind::Zero) || (b.kind == Kind::Zero);
    if (prod_zero && c.kind == Kind::Zero) {
        int zs = (ps == cs) ? ps : (rm == RM_RDN ? 1 : 0);
        return {fmt.zero(zs), 0};
    }
    if (prod_zero) {
        // Exact addend c, with value = c.sig * 2^(c.exp - (p-1))
        return round_u256(fmt, cs, U256::from_u64(c.sig), c.exp - fmt.f(), rm);
    }

    // Exact product: sig_a * sig_b * 2^(a.exp + b.exp - 2*(p-1))
    __uint128_t prod128 = __uint128_t(a.sig) * b.sig;
    int prod_lsb = a.exp + b.exp - 2 * fmt.f();
    if (c.kind == Kind::Zero) {
        return round_u256(fmt, ps, U256::from_u128(prod128), prod_lsb, rm);
    }

    // Align product (<= 106 bits) and addend (<= 53 bits) in U256 with >= 3 guard/sticky bits.
    // Place the larger-exponent term near bit 240 so both fit with full exactness + sticky.
    U256 p_mag = U256::from_u128(prod128);
    U256 c_mag = U256::from_u64(c.sig);
    int p_msb = prod_lsb + p_mag.bit_length() - 1;
    int c_msb = c.exp;
    int top_msb = p_msb > c_msb ? p_msb : c_msb;
    // Choose common LSB so top_msb sits at bit 240 -> shift_p = (prod_lsb - common_lsb)
    int common_lsb = top_msb - 240;

    auto align_to = [&](const U256 &m, int m_lsb) -> U256 {
        int d = m_lsb - common_lsb;
        return d >= 0 ? U256::shl(m, d) : U256::shr_sticky(m, -d);
    };
    U256 pa = align_to(p_mag, prod_lsb);
    U256 ca = align_to(c_mag, c.exp - fmt.f());

    if (ps == cs) {
        return round_u256(fmt, ps, U256::add(pa, ca), common_lsb, rm);
    }
    int order = U256::cmp(pa, ca);
    if (order == 0) {
        return {fmt.zero(rm == RM_RDN ? 1 : 0), 0};
    }
    if (order > 0) {
        return round_u256(fmt, ps, U256::sub(pa, ca), common_lsb, rm);
    }
    return round_u256(fmt, cs, U256::sub(ca, pa), common_lsb, rm);
}

inline Unpacked widen_exact(const Format &src, const Format &dst, uint64_t bits) {
    Unpacked u = unpack(src, bits);
    if (u.kind == Kind::Finite) {
        u.sig <<= (dst.p - src.p);
    }
    return u;
}

inline FpRes fp_fma(const Format &fmt, uint64_t a, uint64_t b, uint64_t c,
                    bool neg_prod, bool neg_c, uint8_t rm) {
    return fp_fma_unpacked(fmt, unpack(fmt, a), unpack(fmt, b), unpack(fmt, c), neg_prod, neg_c, rm);
}

inline FpRes fp_add(const Format &fmt, uint64_t a, uint64_t b, bool sub, uint8_t rm) {
    return fp_fma(fmt, a, fmt.one(), b, false, sub, rm);
}

inline FpRes fp_mul(const Format &fmt, uint64_t a, uint64_t b, uint8_t rm) {
    Unpacked ua = unpack(fmt, a), ub = unpack(fmt, b);
    int ps = ua.sign ^ ub.sign;
    bool snan = (ua.kind == Kind::SNaN) || (ub.kind == Kind::SNaN);
    if (snan || ua.kind == Kind::QNaN || ub.kind == Kind::QNaN) {
        return {fmt.qnan(), uint8_t(snan ? FLAG_NV : 0)};
    }
    if ((ua.kind == Kind::Inf && ub.kind == Kind::Zero) ||
        (ua.kind == Kind::Zero && ub.kind == Kind::Inf)) {
        return {fmt.qnan(), FLAG_NV};
    }
    if (ua.kind == Kind::Inf || ub.kind == Kind::Inf) return {fmt.inf(ps), 0};
    if (ua.kind == Kind::Zero || ub.kind == Kind::Zero) return {fmt.zero(ps), 0};
    __uint128_t prod = __uint128_t(ua.sig) * ub.sig;
    return round_u256(fmt, ps, U256::from_u128(prod), ua.exp + ub.exp - 2 * fmt.f(), rm);
}

inline FpRes fp_div(const Format &fmt, uint64_t a, uint64_t b, uint8_t rm) {
    Unpacked ua = unpack(fmt, a), ub = unpack(fmt, b);
    int qs = ua.sign ^ ub.sign;
    bool snan = (ua.kind == Kind::SNaN) || (ub.kind == Kind::SNaN);
    if (snan || ua.kind == Kind::QNaN || ub.kind == Kind::QNaN) {
        return {fmt.qnan(), uint8_t(snan ? FLAG_NV : 0)};
    }
    if ((ua.kind == Kind::Zero && ub.kind == Kind::Zero) ||
        (ua.kind == Kind::Inf && ub.kind == Kind::Inf)) {
        return {fmt.qnan(), FLAG_NV};
    }
    if (ua.kind == Kind::Inf) return {fmt.inf(qs), 0};
    if (ub.kind == Kind::Zero) return {fmt.inf(qs), FLAG_DZ};
    if (ua.kind == Kind::Zero || ub.kind == Kind::Inf) return {fmt.zero(qs), 0};

    int exp = ua.exp - ub.exp;
    __uint128_t num = ua.sig;
    if (ua.sig < ub.sig) {
        num <<= 1;
        --exp;
    }
    num <<= fmt.p;
    uint64_t q = uint64_t(num / ub.sig);
    bool rem = (num % ub.sig) != 0;
    uint64_t sig_p2 = (q << 1) | (rem ? 1 : 0);
    return round_normalized(fmt, qs, exp, sig_p2, rm);
}

inline FpRes fp_sqrt(const Format &fmt, uint64_t a, uint8_t rm) {
    Unpacked ua = unpack(fmt, a);
    if (ua.kind == Kind::SNaN || ua.kind == Kind::QNaN) {
        return {fmt.qnan(), uint8_t(ua.kind == Kind::SNaN ? FLAG_NV : 0)};
    }
    if (ua.kind == Kind::Zero) return {fmt.zero(ua.sign), 0};
    if (ua.sign == 1) return {fmt.qnan(), FLAG_NV};
    if (ua.kind == Kind::Inf) return {fmt.inf(0), 0};

    // ua = ua.sig * 2^(ua.exp - (p - 1)), with ua.sig in [2^(p-1), 2^p - 1].
    // Make exponent even: value = m * 2^(2 * exp_r), where m in [1, 4).
    int exp_r = (ua.exp >= 0) ? (ua.exp / 2) : ((ua.exp - 1) / 2);
    int odd = ua.exp - 2 * exp_r;  // 0 or 1
    // We want floor(sqrt(m) * 2^p) -> (p + 1) bits (leading 1 at bit p, guard at bit 0).
    // m * 2^(2p) = ua.sig * 2^(p + 1 + odd).
    __uint128_t scaled = __uint128_t(ua.sig) << (fmt.p + 1 + odd);
    uint64_t r = isqrt128(scaled);
    bool exact = (__uint128_t(r) * r == scaled);
    uint64_t sig_p2 = (r << 1) | (exact ? 0 : 1);
    return round_normalized(fmt, 0, exp_r, sig_p2, rm);
}

inline FpRes fp_convert(const Format &src, const Format &dst, uint64_t bits, uint8_t rm) {
    Unpacked u = unpack(src, bits);
    if (u.kind == Kind::SNaN || u.kind == Kind::QNaN) {
        return {dst.qnan(), uint8_t(u.kind == Kind::SNaN ? FLAG_NV : 0)};
    }
    if (u.kind == Kind::Inf) return {dst.inf(u.sign), 0};
    if (u.kind == Kind::Zero) return {dst.zero(u.sign), 0};
    return round_u256(dst, u.sign, U256::from_u64(u.sig), u.exp - src.f(), rm);
}

inline FpRes fp_to_int(const Format &src, uint64_t bits, int int_bits, bool is_signed, uint8_t rm) {
    Unpacked u = unpack(src, bits);
    uint64_t mask = int_bits == 64 ? ~UINT64_C(0) : ((UINT64_C(1) << int_bits) - 1);
    uint64_t max_u = is_signed ? ((UINT64_C(1) << (int_bits - 1)) - 1) : mask;
    uint64_t min_u = is_signed ? (UINT64_C(1) << (int_bits - 1)) : 0;

    if (u.kind == Kind::SNaN || u.kind == Kind::QNaN) return {max_u & mask, FLAG_NV};
    if (u.kind == Kind::Inf) return {(u.sign ? min_u : max_u) & mask, FLAG_NV};
    if (u.kind == Kind::Zero) return {0, 0};

    // Magnitude = u.sig * 2^(u.exp - src.f()).
    if (u.exp >= int_bits + 2) {
        return {(u.sign ? min_u : max_u) & mask, FLAG_NV};
    }
    // Shift u.sig so binary point sits between bit 2 (integer LSB) and bit 1 (guard).
    int shift = (u.exp - src.f()) + 2;
    __uint128_t aligned = 0;
    if (shift >= 0) {
        aligned = __uint128_t(u.sig) << shift;
    } else {
        int rshift = -shift;
        if (rshift >= 64) {
            aligned = u.sig ? 1 : 0;
        } else {
            uint64_t lost = u.sig & ((UINT64_C(1) << rshift) - 1);
            aligned = (u.sig >> rshift) | (lost ? 1 : 0);
        }
    }
    bool lsb = (aligned >> 2) & 1;
    bool guard = (aligned >> 1) & 1;
    bool sticky = aligned & 1;
    bool inexact = guard || sticky;
    __uint128_t mag = (aligned >> 2) + (round_inc(rm, u.sign, lsb, guard, sticky) ? 1 : 0);

    if (is_signed) {
        __uint128_t lim = u.sign ? (__uint128_t(1) << (int_bits - 1))
                                 : ((__uint128_t(1) << (int_bits - 1)) - 1);
        if (mag > lim) return {(u.sign ? min_u : max_u) & mask, FLAG_NV};
        uint64_t res = u.sign ? (UINT64_C(0) - uint64_t(mag)) : uint64_t(mag);
        return {res & mask, uint8_t(inexact ? FLAG_NX : 0)};
    }
    if (u.sign) {
        if (mag != 0) return {0, FLAG_NV};
        return {0, uint8_t(inexact ? FLAG_NX : 0)};
    }
    if (mag > mask) return {mask, FLAG_NV};
    return {uint64_t(mag) & mask, uint8_t(inexact ? FLAG_NX : 0)};
}

inline FpRes int_to_fp(const Format &dst, uint64_t raw, int int_bits, bool is_signed, uint8_t rm) {
    uint64_t mask = int_bits == 64 ? ~UINT64_C(0) : ((UINT64_C(1) << int_bits) - 1);
    uint64_t v = raw & mask;
    if (v == 0) return {dst.zero(0), 0};
    int sign = 0;
    uint64_t mag = v;
    if (is_signed && ((v >> (int_bits - 1)) & 1)) {
        sign = 1;
        mag = (UINT64_C(0) - v) & mask;
    }
    return round_u256(dst, sign, U256::from_u64(mag), 0, rm);
}

inline FpRes fp_minmax(const Format &fmt, uint64_t a, uint64_t b, bool is_max, bool is_num) {
    Unpacked ua = unpack(fmt, a), ub = unpack(fmt, b);
    bool snan = (ua.kind == Kind::SNaN) || (ub.kind == Kind::SNaN);
    bool nan_a = (ua.kind == Kind::SNaN) || (ua.kind == Kind::QNaN);
    bool nan_b = (ub.kind == Kind::SNaN) || (ub.kind == Kind::QNaN);
    uint8_t fl = snan ? FLAG_NV : 0;
    if (nan_a || nan_b) {
        if (is_num || (nan_a && nan_b)) return {fmt.qnan(), fl};
        return {nan_a ? b : a, fl};
    }
    if (ua.kind == Kind::Zero && ub.kind == Kind::Zero) {
        int s = is_max ? (ua.sign & ub.sign) : (ua.sign | ub.sign);
        return {fmt.zero(s), 0};
    }
    bool a_lt_b = (ua.sign != ub.sign) ? (ua.sign == 1) : ((a < b) ^ (ua.sign == 1));
    return {(is_max ? !a_lt_b : a_lt_b) ? a : b, 0};
}

enum class CmpMode { Eq, Ne, Lt, Le, Gt, Ge, Ltq, Leq };

inline FpRes fp_cmp(const Format &fmt, uint64_t a, uint64_t b, CmpMode mode) {
    Unpacked ua = unpack(fmt, a), ub = unpack(fmt, b);
    bool snan = (ua.kind == Kind::SNaN) || (ub.kind == Kind::SNaN);
    bool nan = snan || (ua.kind == Kind::QNaN) || (ub.kind == Kind::QNaN);
    bool signaling = (mode == CmpMode::Lt || mode == CmpMode::Le ||
                      mode == CmpMode::Gt || mode == CmpMode::Ge);
    uint8_t fl = (snan || (signaling && nan)) ? FLAG_NV : 0;
    if (nan) return {mode == CmpMode::Ne ? UINT64_C(1) : UINT64_C(0), fl};
    bool eq = (a == b) || (ua.kind == Kind::Zero && ub.kind == Kind::Zero);
    bool lt = !eq && ((ua.sign != ub.sign) ? (ua.sign == 1) : ((a < b) ^ (ua.sign == 1)));
    bool res = false;
    switch (mode) {
        case CmpMode::Eq: res = eq; break;
        case CmpMode::Ne: res = !eq; break;
        case CmpMode::Lt: case CmpMode::Ltq: res = lt; break;
        case CmpMode::Le: case CmpMode::Leq: res = lt || eq; break;
        case CmpMode::Gt: res = !lt && !eq; break;
        case CmpMode::Ge: res = !lt; break;
    }
    return {res ? UINT64_C(1) : UINT64_C(0), fl};
}

inline uint64_t fp_class(const Format &fmt, uint64_t a) {
    int sign = int((a >> (fmt.w() - 1)) & 1);
    uint64_t exp = (a >> fmt.f()) & fmt.exp_mask();
    uint64_t frac = a & fmt.frac_mask();
    if (exp == fmt.exp_mask()) {
        if (frac == 0) return sign ? (1u << 0) : (1u << 7);
        return ((frac >> (fmt.f() - 1)) & 1) ? (1u << 9) : (1u << 8);
    }
    if (exp == 0) {
        if (frac == 0) return sign ? (1u << 3) : (1u << 4);
        return sign ? (1u << 2) : (1u << 5);
    }
    return sign ? (1u << 1) : (1u << 6);
}

inline uint64_t fp_sgnj(const Format &fmt, uint64_t a, uint64_t b, int sub) {
    uint64_t mag = a & (fmt.sign_bit() - 1);
    int sa = int((a >> (fmt.w() - 1)) & 1);
    int sb = int((b >> (fmt.w() - 1)) & 1);
    int sout = (sub == 0) ? sb : (sub == 1) ? (sb ^ 1) : (sa ^ sb);
    return (uint64_t(sout) << (fmt.w() - 1)) | mag;
}

inline FpRes fp_round_to_int(const Format &fmt, uint64_t a, uint8_t rm, bool exact_nx) {
    Unpacked u = unpack(fmt, a);
    if (u.kind == Kind::SNaN || u.kind == Kind::QNaN) {
        return {fmt.qnan(), uint8_t(u.kind == Kind::SNaN ? FLAG_NV : 0)};
    }
    if (u.kind == Kind::Inf || u.kind == Kind::Zero || u.exp >= fmt.f()) {
        return {a, 0};
    }
    // 0 < |a| < 2^f: align binary point between bit 2 and bit 1.
    int shift = (u.exp - fmt.f()) + 2;
    uint64_t aligned = 0;
    if (shift >= 0) {
        aligned = u.sig << shift;
    } else {
        int rshift = -shift;
        if (rshift >= 64) {
            aligned = u.sig ? 1 : 0;
        } else {
            uint64_t lost = u.sig & ((UINT64_C(1) << rshift) - 1);
            aligned = (u.sig >> rshift) | (lost ? 1 : 0);
        }
    }
    bool lsb = (aligned >> 2) & 1;
    bool guard = (aligned >> 1) & 1;
    bool sticky = aligned & 1;
    bool inexact = guard || sticky;
    uint64_t q = (aligned >> 2) + (round_inc(rm, u.sign, lsb, guard, sticky) ? 1 : 0);
    uint8_t fl = (exact_nx && inexact) ? FLAG_NX : 0;
    if (q == 0) return {fmt.zero(u.sign), fl};
    return {round_u256(fmt, u.sign, U256::from_u64(q), 0, rm).val, fl};
}

inline FpRes fp_cvtmod_w_d(uint64_t a) {
    FpRes rtz = fp_to_int(FMT_FP64, a, 32, true, RM_RTZ);
    Unpacked u = unpack(FMT_FP64, a);
    uint64_t res = 0;
    if (u.kind == Kind::Finite && u.exp >= 0 && u.exp < FMT_FP64.f() + 32) {
        uint32_t mag = 0;
        if (u.exp >= FMT_FP64.f()) {
            mag = uint32_t(u.sig << (u.exp - FMT_FP64.f()));
        } else {
            mag = uint32_t(u.sig >> (FMT_FP64.f() - u.exp));
        }
        uint32_t s32 = u.sign ? (UINT32_C(0) - mag) : mag;
        res = uint64_t(int64_t(int32_t(s32)));
    }
    return {res, rtz.flags};
}

inline uint64_t fp_fli(const Format &fmt, int idx) {
    if (idx == 30) return fmt.inf(0);
    if (idx == 31) return fmt.qnan();
    static constexpr int powers[30] = {
        0, 0, -16, -15, -8, -7, -4, -3,
        -2, -2, -2, -2, -1, -1, -1, -1,
        0, 0, 0, 0, 1, 1, 1,
        2, 3, 4, 7, 8, 15, 16
    };
    int pwr = (idx == 1) ? fmt.emin() : powers[idx];
    int frac_q = (idx >= 8 && idx <= 22) ? (idx % 4) : 0;
    int k = pwr + fmt.bias();
    uint64_t mag = 0;
    if (k <= 0) {
        mag = UINT64_C(1) << (fmt.f() + k - 1);
    } else if (k >= int(fmt.exp_mask())) {
        mag = fmt.exp_mask() << fmt.f();
    } else {
        mag = (uint64_t(k * 4 + frac_q)) << (fmt.f() - 2);
    }
    return (idx == 0) ? (mag | fmt.sign_bit()) : mag;
}

inline FpRes fp_est7(const Format &fmt, uint64_t a, uint8_t rm, bool is_rec7) {
    static constexpr uint8_t RSQRT7[128] = {
        52,51,50,48,47,46,44,43,42,41,40,39,38,36,35,34,
        33,32,31,30,30,29,28,27,26,25,24,23,23,22,21,20,
        19,19,18,17,16,16,15,14,14,13,12,12,11,10,10, 9,
         9, 8, 7, 7, 6, 6, 5, 4, 4, 3, 3, 2, 2, 1, 1, 0,
        127,125,123,121,119,118,116,114,113,111,109,108,106,105,103,102,
        100, 99, 97, 96, 95, 93, 92, 91, 90, 88, 87, 86, 85, 84, 83, 82,
         80, 79, 78, 77, 76, 75, 74, 73, 72, 71, 70, 70, 69, 68, 67, 66,
         65, 64, 63, 63, 62, 61, 60, 59, 59, 58, 57, 56, 56, 55, 54, 53
    };
    static constexpr uint8_t REC7[128] = {
        127,125,123,121,119,117,116,114,112,110,109,107,105,104,102,100,
         99, 97, 96, 94, 93, 91, 90, 88, 87, 85, 84, 83, 81, 80, 79, 77,
         76, 75, 74, 72, 71, 70, 69, 68, 66, 65, 64, 63, 62, 61, 60, 59,
         58, 57, 56, 55, 54, 53, 52, 51, 50, 49, 48, 47, 46, 45, 44, 43,
         42, 41, 40, 40, 39, 38, 37, 36, 35, 35, 34, 33, 32, 31, 31, 30,
         29, 28, 28, 27, 26, 25, 25, 24, 23, 23, 22, 21, 21, 20, 19, 19,
         18, 17, 17, 16, 15, 15, 14, 14, 13, 12, 12, 11, 11, 10,  9,  9,
          8,  8,  7,  7,  6,  5,  5,  4,  4,  3,  3,  2,  2,  1,  1,  0
    };
    Unpacked u = unpack(fmt, a);
    if (u.kind == Kind::SNaN || u.kind == Kind::QNaN) {
        return {fmt.qnan(), uint8_t(u.kind == Kind::SNaN ? FLAG_NV : 0)};
    }
    if (u.kind == Kind::Zero) return {fmt.inf(u.sign), FLAG_DZ};
    if (!is_rec7) {
        if (u.sign) return {fmt.qnan(), FLAG_NV};
        if (u.kind == Kind::Inf) return {0, 0};
        int norm_exp = u.exp + fmt.bias();
        uint64_t norm_frac = u.sig & fmt.frac_mask();
        int idx = ((norm_exp & 1) << 6) | int(norm_frac >> (fmt.f() - 6));
        uint64_t sig_out = RSQRT7[idx];
        uint64_t exp_out = uint64_t((3 * fmt.bias() - 1 - norm_exp) >> 1);
        return {(exp_out << fmt.f()) | (sig_out << (fmt.f() - 7)), 0};
    }
    if (u.kind == Kind::Inf) return {fmt.zero(u.sign), 0};
    int norm_exp = u.exp + fmt.bias();
    uint64_t norm_frac = u.sig & fmt.frac_mask();
    if (norm_exp < -1) {
        bool ovf_inf = (rm == RM_RNE) || (rm == RM_RMM) ||
                       (rm == RM_RDN && u.sign == 1) || (rm == RM_RUP && u.sign == 0);
        return {ovf_inf ? fmt.inf(u.sign) : fmt.max_finite(u.sign), uint8_t(FLAG_OF | FLAG_NX)};
    }
    int idx = int(norm_frac >> (fmt.f() - 7));
    uint64_t sig_out = REC7[idx];
    int rec_exp = 2 * fmt.bias() - 1 - norm_exp;
    uint64_t sbit = uint64_t(u.sign) << (fmt.w() - 1);
    if (rec_exp == 0) {
        return {sbit | (UINT64_C(1) << (fmt.f() - 1)) | (sig_out << (fmt.f() - 8)), 0};
    }
    if (rec_exp == -1) {
        return {sbit | (UINT64_C(1) << (fmt.f() - 2)) | (sig_out << (fmt.f() - 9)), 0};
    }
    return {sbit | (uint64_t(rec_exp) << fmt.f()) | (sig_out << (fmt.f() - 7)), 0};
}

// ---------------------------------------------------------------------------
// Scalar DitDahA1Fpu golden model
// ---------------------------------------------------------------------------

struct ScalarResult {
    uint64_t value;
    uint8_t flags;
};

inline uint64_t box_fp(int flen, uint64_t val, int w) {
    uint64_t lo = w == 64 ? val : (val & ((UINT64_C(1) << w) - 1));
    if (w == flen) return lo;
    uint64_t flen_mask = flen == 64 ? ~UINT64_C(0) : ((UINT64_C(1) << flen) - 1);
    uint64_t ones = flen_mask & ~((UINT64_C(1) << w) - 1);
    return ones | lo;
}

inline uint64_t unbox_fp(int flen, uint64_t val, const Format &fmt) {
    int w = fmt.w();
    if (w == flen) return w == 64 ? val : (val & ((UINT64_C(1) << w) - 1));
    uint64_t flen_mask = flen == 64 ? ~UINT64_C(0) : ((UINT64_C(1) << flen) - 1);
    uint64_t expected_hi = (flen_mask >> w);
    uint64_t actual_hi = (val & flen_mask) >> w;
    if (actual_hi != expected_hi) return fmt.qnan();
    return val & ((UINT64_C(1) << w) - 1);
}

inline uint64_t sext(uint64_t v, int bits) {
    if (bits == 64) return v;
    uint64_t m = UINT64_C(1) << (bits - 1);
    uint64_t lo = v & ((UINT64_C(1) << bits) - 1);
    return (lo ^ m) - m;
}

inline ScalarResult eval_scalar(int flen, uint32_t ins, uint8_t rm,
                                uint64_t raw_a, uint64_t raw_b, uint64_t raw_c) {
    uint32_t opcode = ins & 0x7f;
    uint32_t op = ins >> 27;
    uint32_t fmt_code = (ins >> 25) & 3;
    uint32_t rs2 = (ins >> 20) & 31;
    uint32_t rs1 = (ins >> 15) & 31;
    uint32_t sub = (ins >> 12) & 7;
    const Format &fmt = fmt_code == 0 ? FMT_FP32 : fmt_code == 1 ? FMT_FP64 : FMT_FP16;

    if (opcode != 83) {
        // FMADD=67, FMSUB=71, FNMSUB=75, FNMADD=79
        uint32_t ctrl = (ins >> 2) & 3;
        uint64_t a = unbox_fp(flen, raw_a, fmt);
        uint64_t b = unbox_fp(flen, raw_b, fmt);
        uint64_t c = unbox_fp(flen, raw_c, fmt);
        FpRes r = fp_fma(fmt, a, b, c, (ctrl & 2) != 0, (ctrl & 1) != 0, rm);
        return {box_fp(flen, r.val, fmt.w()), r.flags};
    }

    uint64_t a = unbox_fp(flen, raw_a, fmt);
    uint64_t b = unbox_fp(flen, raw_b, fmt);

    switch (op) {
        case 0: {
            FpRes r = fp_add(fmt, a, b, false, rm);
            return {box_fp(flen, r.val, fmt.w()), r.flags};
        }
        case 1: {
            FpRes r = fp_add(fmt, a, b, true, rm);
            return {box_fp(flen, r.val, fmt.w()), r.flags};
        }
        case 2: {
            FpRes r = fp_mul(fmt, a, b, rm);
            return {box_fp(flen, r.val, fmt.w()), r.flags};
        }
        case 3: {
            FpRes r = fp_div(fmt, a, b, rm);
            return {box_fp(flen, r.val, fmt.w()), r.flags};
        }
        case 11: {
            FpRes r = fp_sqrt(fmt, a, rm);
            return {box_fp(flen, r.val, fmt.w()), r.flags};
        }
        case 4:
            return {box_fp(flen, fp_sgnj(fmt, a, b, int(sub)), fmt.w()), 0};
        case 5: {
            FpRes r = fp_minmax(fmt, a, b, (sub & 1) != 0, (sub & 2) != 0);
            return {box_fp(flen, r.val, fmt.w()), r.flags};
        }
        case 20: {
            CmpMode cm = sub == 2 ? CmpMode::Eq : sub == 1 ? CmpMode::Lt :
                         sub == 0 ? CmpMode::Le : sub == 4 ? CmpMode::Leq : CmpMode::Ltq;
            FpRes r = fp_cmp(fmt, a, b, cm);
            return {r.val, r.flags};
        }
        case 28:
            if (sub == 1) return {fp_class(fmt, a), 0};
            return {sext(raw_a, fmt.w()), 0};
        case 30:
            if (rs2 == 1) return {box_fp(flen, fp_fli(fmt, int(rs1)), fmt.w()), 0};
            return {box_fp(flen, raw_a, fmt.w()), 0};
        case 24: {
            if (fmt_code == 1 && rs2 == 8) {
                FpRes r = fp_cvtmod_w_d(a);
                return {r.val, r.flags};
            }
            int ibits = (rs2 & 2) ? 64 : 32;
            bool is_signed = (rs2 & 1) == 0;
            FpRes r = fp_to_int(fmt, a, ibits, is_signed, rm);
            uint64_t val = ibits == 32 ? sext(r.val, 32) : r.val;
            return {val, r.flags};
        }
        case 26: {
            int ibits = (rs2 & 2) ? 64 : 32;
            bool is_signed = (rs2 & 1) == 0;
            FpRes r = int_to_fp(fmt, raw_a, ibits, is_signed, rm);
            return {box_fp(flen, r.val, fmt.w()), r.flags};
        }
        case 8: {
            if (rs2 == 4 || rs2 == 5) {
                FpRes r = fp_round_to_int(fmt, a, rm, rs2 == 5);
                return {box_fp(flen, r.val, fmt.w()), r.flags};
            }
            if (fmt_code == 0 && rs2 == 6) {
                uint64_t bf = unbox_fp(flen, raw_a, FMT_BF16);
                FpRes r = fp_convert(FMT_BF16, FMT_FP32, bf, rm);
                return {box_fp(flen, r.val, 32), r.flags};
            }
            if (fmt_code == 2 && rs2 == 8) {
                uint64_t f32 = unbox_fp(flen, raw_a, FMT_FP32);
                FpRes r = fp_convert(FMT_FP32, FMT_BF16, f32, rm);
                return {box_fp(flen, r.val, 16), r.flags};
            }
            const Format &src = rs2 == 0 ? FMT_FP32 : rs2 == 1 ? FMT_FP64 : FMT_FP16;
            uint64_t sv = unbox_fp(flen, raw_a, src);
            FpRes r = fp_convert(src, fmt, sv, rm);
            return {box_fp(flen, r.val, fmt.w()), r.flags};
        }
        default:
            throw std::runtime_error("Unsupported scalar FP op");
    }
}

// ---------------------------------------------------------------------------
// Vector DitDahA1VectorFpu / DitDahA1VectorFmaOnly golden model
// ---------------------------------------------------------------------------

struct VectorResult {
    uint64_t result;
    uint64_t resultHi;
    uint8_t fflags;
    uint8_t maskResult;
    uint8_t tag;
    uint8_t byteMask;
    uint8_t byteMaskHi;
};

inline uint64_t get_lane128(uint64_t lo, uint64_t hi, int w, int idx) {
    int bit = idx * w;
    uint64_t src = bit < 64 ? lo : hi;
    int off = bit & 63;
    uint64_t m = w == 64 ? ~UINT64_C(0) : ((UINT64_C(1) << w) - 1);
    return (src >> off) & m;
}

inline void set_lane128(uint64_t &lo, uint64_t &hi, int w, int idx, uint64_t val) {
    int bit = idx * w;
    uint64_t m = w == 64 ? ~UINT64_C(0) : ((UINT64_C(1) << w) - 1);
    int off = bit & 63;
    if (bit < 64) lo |= (val & m) << off;
    else hi |= (val & m) << off;
}

inline VectorResult eval_vector(int op, int sew, int shape, uint8_t frm, bool masked,
                                uint64_t vs1, uint64_t vs2, uint64_t vs2Hi, uint64_t vd,
                                uint8_t mask, uint8_t elemActive, uint8_t byteMask,
                                uint8_t byteMaskHi, uint8_t tag) {
    const int w = 8 << sew;
    const int n = 64 / w;
    const bool wide = shape == 1;
    const bool narrow = shape == 2;

    VectorResult out{0, 0, 0, 0, tag, byteMask, byteMaskHi};
    auto lane_active = [&](int i) -> bool {
        return (((sew == 0 ? byteMask : elemActive) >> i) & 1) != 0;
    };

    // Conversions: ops 31..38, 41, 42
    if ((op >= 31 && op <= 38) || op == 41 || op == 42) {
        const int iw = narrow ? 2 * w : w;
        const int ow = wide ? 2 * w : w;
        const uint8_t rm = (op == 35 || op == 36) ? RM_RTZ : (op == 38 ? RM_ROD : frm);
        for (int i = 0; i < n; ++i) {
            uint64_t x = get_lane128(vs2, vs2Hi, iw, i);
            FpRes r{0, 0};
            if (op == 41) {
                r = fp_convert(FMT_BF16, FMT_FP32, x, frm);
            } else if (op == 42) {
                r = fp_convert(FMT_FP32, FMT_BF16, x, frm);
            } else if (op == 31 || op == 32 || op == 35 || op == 36) {
                bool is_signed = (op == 32 || op == 36);
                r = fp_to_int(format_of_width(iw), x, ow, is_signed, rm);
            } else if (op == 33 || op == 34) {
                bool is_signed = (op == 34);
                r = int_to_fp(format_of_width(ow), x, iw, is_signed, rm);
            } else {
                r = fp_convert(format_of_width(iw), format_of_width(ow), x, rm);
            }
            set_lane128(out.result, out.resultHi, ow, i, r.val);
            if (lane_active(i)) out.fflags |= r.flags;
        }
        return out;
    }

    // Widening arithmetic & FMA: ops 0, 1, 3, 9..12, 17, 18, 43
    if (wide) {
        const Format &sfmt = (op == 43) ? FMT_BF16 : format_of_width(w);
        const Format &dfmt = format_of_width(2 * w);
        const Unpacked one = unpack(dfmt, dfmt.one());
        for (int i = 0; i < n; ++i) {
            uint64_t e1 = get_lane128(vs1, 0, w, i);
            Unpacked u1 = widen_exact(sfmt, dfmt, e1);
            Unpacked u2 = (op == 17 || op == 18)
                              ? unpack(dfmt, get_lane128(vs2, vs2Hi, 2 * w, i))
                              : widen_exact(sfmt, dfmt, get_lane128(vs2, 0, w, i));
            Unpacked ud = unpack(dfmt, get_lane128(vd, vs2Hi, 2 * w, i));
            FpRes r{0, 0};
            switch (op) {
                case 0: case 17: r = fp_fma_unpacked(dfmt, u2, one, u1, false, false, frm); break;
                case 1: case 18: r = fp_fma_unpacked(dfmt, u2, one, u1, false, true, frm); break;
                case 3: {
                    int ps = u2.sign ^ u1.sign;
                    Unpacked z = unpack(dfmt, dfmt.zero(ps));
                    r = fp_fma_unpacked(dfmt, u2, u1, z, false, false, frm);
                    break;
                }
                case 9: case 43: r = fp_fma_unpacked(dfmt, u1, u2, ud, false, false, frm); break;
                case 10: r = fp_fma_unpacked(dfmt, u1, u2, ud, true, true, frm); break;
                case 11: r = fp_fma_unpacked(dfmt, u1, u2, ud, false, true, frm); break;
                case 12: r = fp_fma_unpacked(dfmt, u1, u2, ud, true, false, frm); break;
                default: throw std::runtime_error("Unsupported widening vector FP op");
            }
            set_lane128(out.result, out.resultHi, 2 * w, i, r.val);
            if (lane_active(i)) out.fflags |= r.flags;
        }
        return out;
    }

    // Single-width vector FP ops
    const Format &fmt = format_of_width(w);
    for (int i = 0; i < n; ++i) {
        uint64_t e1 = get_lane128(vs1, 0, w, i);
        uint64_t e2 = get_lane128(vs2, 0, w, i);
        uint64_t ed = get_lane128(vd, 0, w, i);
        FpRes r{0, 0};
        switch (op) {
            case 0: r = fp_add(fmt, e2, e1, false, frm); break;
            case 1: r = fp_add(fmt, e2, e1, true, frm); break;
            case 2: r = fp_add(fmt, e1, e2, true, frm); break;
            case 3: r = fp_mul(fmt, e2, e1, frm); break;
            case 4: r = fp_div(fmt, e2, e1, frm); break;
            case 5: r = fp_div(fmt, e1, e2, frm); break;
            case 6: r = fp_sqrt(fmt, e2, frm); break;
            case 7: r = fp_est7(fmt, e2, frm, false); break;
            case 8: r = fp_est7(fmt, e2, frm, true); break;
            case 9:  r = fp_fma(fmt, e1, e2, ed, false, false, frm); break;
            case 10: r = fp_fma(fmt, e1, e2, ed, true, true, frm); break;
            case 11: r = fp_fma(fmt, e1, e2, ed, false, true, frm); break;
            case 12: r = fp_fma(fmt, e1, e2, ed, true, false, frm); break;
            case 13: r = fp_fma(fmt, e1, ed, e2, false, false, frm); break;
            case 14: r = fp_fma(fmt, e1, ed, e2, true, true, frm); break;
            case 15: r = fp_fma(fmt, e1, ed, e2, false, true, frm); break;
            case 16: r = fp_fma(fmt, e1, ed, e2, true, false, frm); break;
            case 19: r = fp_minmax(fmt, e2, e1, false, false); break;
            case 20: r = fp_minmax(fmt, e2, e1, true, false); break;
            case 21: r = {fp_sgnj(fmt, e2, e1, 0), 0}; break;
            case 22: r = {fp_sgnj(fmt, e2, e1, 1), 0}; break;
            case 23: r = {fp_sgnj(fmt, e2, e1, 2), 0}; break;
            case 24: r = {fp_class(fmt, e2), 0}; break;
            case 25: case 26: case 27: case 28: case 29: case 30: {
                static constexpr CmpMode modes[6] = {
                    CmpMode::Eq, CmpMode::Ne, CmpMode::Lt, CmpMode::Le, CmpMode::Gt, CmpMode::Ge
                };
                FpRes c = fp_cmp(fmt, e2, e1, modes[op - 25]);
                if (c.val) out.maskResult |= uint8_t(1u << i);
                if (lane_active(i)) out.fflags |= c.flags;
                continue;
            }
            case 39: r = {(masked && !((mask >> i) & 1)) ? e2 : e1, 0}; break;
            case 40: r = {e1, 0}; break;
            default: throw std::runtime_error("Unsupported single-width vector FP op");
        }
        set_lane128(out.result, out.resultHi, w, i, r.val);
        if (lane_active(i)) out.fflags |= r.flags;
    }
    return out;
}

}  // namespace fpu_golden
