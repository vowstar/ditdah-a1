// SPDX-FileCopyrightText: 2026 Huang Rui <vowstar@gmail.com>
// SPDX-License-Identifier: MIT
#include "VFloat.h"
#include <cinttypes>
#include <cstdio>
#include <cstdlib>
#include <random>
#include <vector>

static std::mt19937_64 randomBits(754);

static uint64_t sample(unsigned width, unsigned index, bool bf = false) {
    const unsigned e = width == 64 ? 11 : width == 32 || bf ? 8 : 5;
    const unsigned f = width - e - 1;
    const uint64_t sign = UINT64_C(1) << (width - 1);
    const uint64_t unit = UINT64_C(1) << f;
    const uint64_t inf = sign - unit, one = sign / 2 - unit;
    const uint64_t edge[] = {0, 1, 2, unit - 1, unit, unit + 1, one - 1, one, one + 1,
        one + unit, one - unit, inf - 1, inf, inf + 1, inf + unit / 2, inf + unit - 1};
    if (index >= 32) return randomBits() & (sign * 2 - 1);
    return edge[index / 2] | (index % 2 ? sign : 0);
}

static uint64_t packed(unsigned w, int index, bool bf) {
    uint64_t result = 0;
    for (unsigned i = 0; i < 64; i += w)
        result |= sample(w, index < 32 ? (index + i / w) % 32 : index, bf) << i;
    return result;
}

// (1 + ulp) * (1 - ulp) - 1 leaves a bit below the rounded product.
static uint64_t cancellation(unsigned w, int arg, unsigned signs) {
    uint64_t one = sample(w, 14);
    uint64_t magnitude = arg == 0 ? one + 1 : arg == 1 ? one - 2 : one;
    return magnitude | (uint64_t((signs >> arg) & 1) << (w - 1));
}

int main(int argc, char **argv) {
    Verilated::commandArgs(argc, argv);
    VFloat dut;
    int issued = 0, returned = 0, cycle = 0, stalls = 0, flushes = 0;
    auto tick = [&]() {
        dut.clock = 0;
        dut.eval();
#ifdef SCALAR
        bool ready = dut.input_ready, valid = dut.output_valid;
        bool send = ready && dut.input_valid;
        bool receive = valid && dut.output_ready;
        std::printf("%d%d", ready, valid);
        if (valid) std::printf(" %016" PRIx64 " %02x", uint64_t(dut.output_bits_value), dut.output_bits_flags);
#else
        bool ready = dut.req_ready, valid = dut.resp_valid;
        bool send = ready && dut.req_valid && !dut.flush;
        bool receive = valid && dut.resp_ready;
        std::printf("%d%d", ready, valid);
        if (valid) std::printf(" %016" PRIx64 " %016" PRIx64 " %x %x %x %x %x",
            uint64_t(dut.resp_bits_result), uint64_t(dut.resp_bits_resultHi), dut.resp_bits_fflags,
            dut.resp_bits_maskResult, dut.resp_bits_tag, dut.resp_bits_byteMask, dut.resp_bits_byteMaskHi);
        flushes += dut.flush;
#endif
        std::puts("");
        issued += send;
        returned += receive;
        stalls += valid && !receive;
        dut.clock = 1;
        dut.eval();
        ++cycle;
        return send;
    };
    dut.reset = 1;
    for (int i = 0; i < 3; ++i) tick();
    dut.reset = 0;
    const int count = argc > 1 ? std::atoi(argv[1]) : 128;
#ifdef SCALAR
    const bool sweep = argc > 2 && std::atoi(argv[2]);
    for (int fmt : {0, 1, 2}) {
        int w = fmt == 0 ? 32 : fmt == 1 ? 64 : 16;
        if (w > FLEN) continue;
        std::vector<uint32_t> ops;
        auto add = [&](uint32_t op, int rs = 0, int sub = 0) {
            ops.push_back((op << 27) | (fmt << 25) | (rs << 20) | (sub << 12) | 83);
        };
        for (int op : {0, 1, 2, 3, 11, 28, 30}) add(op);
        for (int sub : {0, 1, 2}) add(4, 0, sub);
        for (int sub : {0, 1, 2, 3}) add(5, 0, sub);
        for (int sub : {0, 1, 2, 4, 5}) add(20, 0, sub);
        for (int rs : {0, 1, 2, 3}) { add(24, rs); add(26, rs); }
        for (int rs : {0, 1, 2, 4, 5})
            if (rs != fmt && !(rs == 1 && FLEN == 32)) add(8, rs);
        if (fmt == 1) add(24, 8);
        if (fmt == 0) add(8, 6);
        if (fmt == 2) add(8, 8);
        add(28, 0, 1);
        add(30, 1);
        for (unsigned code : {67, 71, 75, 79}) ops.push_back(code | (fmt << 25));
        if (sweep) {
            ops.clear();
            if (fmt == 2) {
                add(11);
                add(28, 0, 1);
                for (int rs : {4, 5}) add(8, rs);
                for (int rs : {0, 1, 2, 3}) add(24, rs);
            } else {
                add(8, 2);
                if (fmt == 0) add(8, 6);
            }
        }
        for (auto ins : ops) for (int rm = 0; rm < 5; ++rm) for (int i = 0; i < count; ++i) {
            unsigned op = ins >> 27, rs = (ins >> 20) & 31;
            int src = op == 8 && rs < 3 ? (rs == 0 ? 32 : rs == 1 ? 64 : 16) : w;
            if (op == 8 && rs == 6) src = 16;
            if (op == 8 && rs == 8) src = 32;
            auto operand = [&](int n, int j) {
                uint64_t mask = n == 64 ? 0 : UINT64_MAX << n;
                return sample(n, j, op == 8 && rs == 6) | (i % 41 == 40 ? 0 : mask);
            };
            dut.input_bits_a = op == 26 ? sample(64, i) : operand(src, i);
            if (sweep) dut.input_bits_a = UINT64_C(0xffffffffffff0000) | i;
            dut.input_bits_b = operand(w, i < 32 ? (i * 7 + rm) % 32 : i);
            dut.input_bits_c = operand(w, i < 32 ? (i * 11 + rm) % 32 : i);
            if ((ins & 127) != 83 && i >= 32 && i < 40) {
                uint64_t box = w == 64 ? 0 : UINT64_MAX << w;
                dut.input_bits_a = box | cancellation(w, 0, i - 32);
                dut.input_bits_b = box | cancellation(w, 1, i - 32);
                dut.input_bits_c = box | cancellation(w, 2, i - 32);
            }
            if (i % 37 == 13) {
                dut.input_valid = 0;
                dut.output_ready = 1;
                tick();
            }
            dut.input_bits_roundingMode = rm;
            dut.input_bits_instruction = ins | ((i % 32) << 15);
            dut.input_valid = 1;
            std::printf("S %08x %d %016" PRIx64 " %016" PRIx64 " %016" PRIx64 "\n",
                dut.input_bits_instruction, rm, uint64_t(dut.input_bits_a),
                uint64_t(dut.input_bits_b), uint64_t(dut.input_bits_c));
            for (int wait = 0;; ++wait) {
                if (wait > 128) return 2;
                dut.output_ready = randomBits() % 4 != 0;
                if (tick()) break;
            }
        }
    }
    dut.input_valid = 0;
    dut.output_ready = 1;
#else
    for (int op = 0; op <= 43; ++op) for (int sew = 0; sew <= 3; ++sew)
    for (int shape = 0; shape < 3; ++shape) {
        bool wide = shape == 1, narrow = shape == 2;
        bool cvt = op >= 31 && op <= 38;
        bool stream = op <= 3 || (op >= 9 && op <= 16);
#ifdef STREAM_ONLY
        if (!stream || shape) continue;
#endif
        if (sew == 3 && shape) continue;
        if (sew == 0 && !((wide && (op == 33 || op == 34)) ||
            (narrow && (op == 31 || op == 32 || op == 35 || op == 36)))) continue;
        if (op >= 41) {
            if (sew != 1 || shape != (op == 42 ? 2 : 1)) continue;
        } else if (cvt) {
            if ((op == 37 && !shape) || (op == 38 && !narrow)) continue;
        } else if (op == 17 || op == 18) {
            if (!wide) continue;
        } else if (shape && !(wide && (op <= 1 || op == 3 || (op >= 9 && op <= 12)))) continue;
        for (int rm = 0; rm < 5; ++rm) for (int i = 0; i < count; ++i) {
            int w = 8 << sew;
            dut.req_valid = 1;
            dut.req_bits_tag = issued % 16;
            dut.req_bits_op = op;
            dut.req_bits_sew = sew;
            dut.req_bits_frm = rm;
            dut.req_bits_widening = wide;
            dut.req_bits_narrowing = narrow;
            dut.req_bits_masked = i % 2;
            dut.req_bits_vs1 = packed(w, i < 32 ? (i * 7 + rm) % 32 : i, op == 43);
            dut.req_bits_vs2 = packed(narrow || op == 17 || op == 18 ? 2*w : w, i, op >= 41 && op != 42);
            dut.req_bits_vs2Hi = randomBits();
            dut.req_bits_vd = packed(wide ? 2*w : w, i < 32 ? (i * 11 + rm) % 32 : i, false);
            if (op >= 9 && op <= 16 && !shape && i >= 32 && i < 40) {
                auto fill = [&](int arg) {
                    uint64_t x = cancellation(w, arg, i - 32);
                    for (int k = w; k < 64; k *= 2) x |= x << k;
                    return x;
                };
                dut.req_bits_vs1 = fill(0);
                dut.req_bits_vs2 = fill(op <= 12 ? 1 : 2);
                dut.req_bits_vd = fill(op <= 12 ? 2 : 1);
            }
            if (op == 42 && i >= 32 && i < 48) {
                // The subnormal boundary and the overflow midpoint in both signs.
                uint64_t delta = (i - 32) % 8;
                auto pair = [&](uint64_t base) {
                    uint64_t x = base + delta - 4;
                    return x | ((x | 0x80000000) << 32);
                };
                dut.req_bits_vs2 = pair(0x007f8000);
                dut.req_bits_vs2Hi = pair(0x007fc000);
                if (i >= 40) dut.req_bits_vs2 = pair(0x7f7f8000);
            }
            if (i % 37 == 13) {
                dut.req_valid = 0;
                dut.resp_ready = 1;
                dut.flush = 0;
                tick();
                dut.req_valid = 1;
            }
            dut.req_bits_mask = randomBits() & 15;
            dut.req_bits_elemActive = i < 48 ? 15 : randomBits() & 15;
            dut.req_bits_byteMask = i < 48 ? 255 : randomBits() & 255;
            dut.req_bits_byteMaskHi = randomBits() & 255;
            std::printf("V %d %d %d %d %d %016" PRIx64 " %016" PRIx64 " %016" PRIx64 " %016" PRIx64 "\n",
                op, sew, shape, rm, i, uint64_t(dut.req_bits_vs1), uint64_t(dut.req_bits_vs2),
                uint64_t(dut.req_bits_vs2Hi), uint64_t(dut.req_bits_vd));
            for (int wait = 0;; ++wait) {
                if (wait > 128) return 2;
                dut.resp_ready = randomBits() % 4 != 0;
                dut.flush = i > 32 && randomBits() % 257 == 0;
                if (tick()) break;
            }
        }
    }
    dut.flush = 0;
    dut.req_valid = 0;
    dut.resp_ready = 1;
#endif
    for (int i = 0; i < 128; ++i) tick();
    std::fprintf(stderr, "issued=%d returned=%d cycles=%d stalls=%d flushes=%d\n",
                 issued, returned, cycle, stalls, flushes);
    return returned && (flushes || returned == issued) ? 0 : 1;
}
