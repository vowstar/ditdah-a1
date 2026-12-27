// SPDX-FileCopyrightText: 2026 Huang Rui <vowstar@gmail.com>
// SPDX-License-Identifier: MIT
#include "VFloat.h"
#include "fpu_golden.hpp"
#include <cinttypes>
#include <cstdio>
#include <cstdlib>
#include <deque>
#include <random>
#include <string>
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
    const int count = argc > 1 ? std::atoi(argv[1]) : 128;
    const bool sweep = argc > 2 && std::atoi(argv[2]);
    // mutate: 0=normal, 1=flip value/result bit on a response, 2=flip flags bit on a response
    const int mutate = argc > 3 ? std::atoi(argv[3]) : 0;

    int issued = 0, returned = 0, checked = 0, cycle = 0, stalls = 0, flushes = 0, errors = 0;

#ifdef SCALAR
    struct Pending {
        fpu_golden::ScalarResult exp;
        uint32_t ins;
        uint8_t rm;
        uint64_t a, b, c;
    };
    std::deque<Pending> queue;
    bool stalled = false;
    uint64_t stall_val = 0;
    uint8_t stall_flags = 0;
#else
    struct Pending {
        fpu_golden::VectorResult exp;
        int op, sew, shape, rm, idx;
        uint64_t vs1, vs2, vs2Hi, vd;
        uint8_t mask, elemActive, byteMask, byteMaskHi, tag;
    };
    std::deque<Pending> queue;
    bool stalled = false;
    fpu_golden::VectorResult stall_out{};
    int cur_op = 0, cur_sew = 0, cur_shape = 0, cur_rm = 0, cur_idx = 0;
#endif

    auto tick = [&]() {
        dut.clock = 0;
        dut.eval();
#ifdef SCALAR
        bool ready = dut.input_ready, valid = dut.output_valid;
        bool send = !dut.reset && ready && dut.input_valid;
        bool receive = !dut.reset && valid && dut.output_ready;
        uint64_t got_val = uint64_t(dut.output_bits_value);
        uint8_t got_flags = uint8_t(dut.output_bits_flags);

        if (dut.reset) {
            queue.clear();
            stalled = false;
        } else {
            if (stalled) {
                if (!valid || got_val != stall_val || got_flags != stall_flags) {
                    if (errors < 5) {
                        std::fprintf(stderr,
                            "Cycle %d: scalar output changed under stall (valid=%d val=%016" PRIx64
                            " vs %016" PRIx64 ", flags=%02x vs %02x)\n",
                            cycle, int(valid), got_val, stall_val, got_flags, stall_flags);
                    }
                    ++errors;
                }
            }
            if (send) {
                auto exp = fpu_golden::eval_scalar(
                    FLEN, dut.input_bits_instruction, dut.input_bits_roundingMode,
                    uint64_t(dut.input_bits_a), uint64_t(dut.input_bits_b), uint64_t(dut.input_bits_c));
                queue.push_back({exp, dut.input_bits_instruction, uint8_t(dut.input_bits_roundingMode),
                    uint64_t(dut.input_bits_a), uint64_t(dut.input_bits_b), uint64_t(dut.input_bits_c)});
            }
            if (valid && queue.empty()) {
                if (errors < 5) {
                    std::fprintf(stderr, "Cycle %d: spurious scalar output_valid\n", cycle);
                }
                ++errors;
            }
            if (receive) {
                if (!queue.empty()) {
                    const auto &p = queue.front();
                    uint64_t cmp_val = got_val;
                    uint8_t cmp_flags = got_flags;
                    if (mutate == 1 && checked == 7) cmp_val ^= 1;
                    if (mutate == 2 && checked == 7) cmp_flags ^= 1;
                    if (cmp_val != p.exp.value || cmp_flags != p.exp.flags) {
                        if (errors < 5) {
                            std::fprintf(stderr,
                                "Scalar mismatch at cycle %d (ins=%08x rm=%u a=%016" PRIx64
                                " b=%016" PRIx64 " c=%016" PRIx64 "): "
                                "expected val=%016" PRIx64 " flags=%02x, got val=%016" PRIx64 " flags=%02x\n",
                                cycle, p.ins, p.rm, p.a, p.b, p.c,
                                p.exp.value, p.exp.flags, cmp_val, cmp_flags);
                        }
                        ++errors;
                    }
                    queue.pop_front();
                    ++checked;
                }
                stalled = false;
            } else if (valid) {
                stalled = true;
                stall_val = got_val;
                stall_flags = got_flags;
            } else {
                stalled = false;
            }
        }
#else
        bool ready = dut.req_ready, valid = dut.resp_valid;
        bool flush = dut.flush != 0;
        bool send = !dut.reset && ready && dut.req_valid && !flush;
        bool receive = !dut.reset && valid && dut.resp_ready && !flush;
        fpu_golden::VectorResult got{
            uint64_t(dut.resp_bits_result),
            uint64_t(dut.resp_bits_resultHi),
            uint8_t(dut.resp_bits_fflags),
            uint8_t(dut.resp_bits_maskResult),
            uint8_t(dut.resp_bits_tag),
            uint8_t(dut.resp_bits_byteMask),
            uint8_t(dut.resp_bits_byteMaskHi)
        };

        if (dut.reset) {
            queue.clear();
            stalled = false;
        } else if (flush) {
            if (valid) {
                if (errors < 5) {
                    std::fprintf(stderr, "Cycle %d: resp_valid high during flush\n", cycle);
                }
                ++errors;
            }
            queue.clear();
            stalled = false;
        } else {
            if (stalled) {
                if (!valid || got.result != stall_out.result || got.resultHi != stall_out.resultHi ||
                    got.fflags != stall_out.fflags || got.maskResult != stall_out.maskResult ||
                    got.tag != stall_out.tag || got.byteMask != stall_out.byteMask ||
                    got.byteMaskHi != stall_out.byteMaskHi) {
                    if (errors < 5) {
                        std::fprintf(stderr, "Cycle %d: vector response changed under stall\n", cycle);
                    }
                    ++errors;
                }
            }
            if (send) {
                auto exp = fpu_golden::eval_vector(
                    cur_op, cur_sew, cur_shape, uint8_t(dut.req_bits_frm), dut.req_bits_masked != 0,
                    uint64_t(dut.req_bits_vs1), uint64_t(dut.req_bits_vs2),
                    uint64_t(dut.req_bits_vs2Hi), uint64_t(dut.req_bits_vd),
                    uint8_t(dut.req_bits_mask), uint8_t(dut.req_bits_elemActive),
                    uint8_t(dut.req_bits_byteMask), uint8_t(dut.req_bits_byteMaskHi),
                    uint8_t(dut.req_bits_tag));
                queue.push_back({exp, cur_op, cur_sew, cur_shape, cur_rm, cur_idx,
                    uint64_t(dut.req_bits_vs1), uint64_t(dut.req_bits_vs2),
                    uint64_t(dut.req_bits_vs2Hi), uint64_t(dut.req_bits_vd),
                    uint8_t(dut.req_bits_mask), uint8_t(dut.req_bits_elemActive),
                    uint8_t(dut.req_bits_byteMask), uint8_t(dut.req_bits_byteMaskHi),
                    uint8_t(dut.req_bits_tag)});
            }
            if (valid && queue.empty()) {
                if (errors < 5) {
                    std::fprintf(stderr, "Cycle %d: spurious vector resp_valid\n", cycle);
                }
                ++errors;
            }
            if (receive) {
                if (!queue.empty()) {
                    const auto &p = queue.front();
                    auto cmp = got;
                    if (mutate == 1 && checked == 7) cmp.result ^= 1;
                    if (mutate == 2 && checked == 7) cmp.fflags ^= 1;
                    if (cmp.result != p.exp.result || cmp.resultHi != p.exp.resultHi ||
                        cmp.fflags != p.exp.fflags || cmp.maskResult != p.exp.maskResult ||
                        cmp.tag != p.exp.tag || cmp.byteMask != p.exp.byteMask ||
                        cmp.byteMaskHi != p.exp.byteMaskHi) {
                        if (errors < 5) {
                            std::fprintf(stderr,
                                "Vector mismatch at cycle %d (op=%d sew=%d shape=%d rm=%d idx=%d "
                                "vs1=%016" PRIx64 " vs2=%016" PRIx64 " vs2Hi=%016" PRIx64 " vd=%016" PRIx64
                                " mask=%x act=%x bm=%02x/%02x): "
                                "exp=(%016" PRIx64 ",%016" PRIx64 ",fl=%02x,m=%x,t=%x,bm=%02x/%02x) "
                                "got=(%016" PRIx64 ",%016" PRIx64 ",fl=%02x,m=%x,t=%x,bm=%02x/%02x)\n",
                                cycle, p.op, p.sew, p.shape, p.rm, p.idx,
                                p.vs1, p.vs2, p.vs2Hi, p.vd, p.mask, p.elemActive, p.byteMask, p.byteMaskHi,
                                p.exp.result, p.exp.resultHi, p.exp.fflags, p.exp.maskResult, p.exp.tag,
                                p.exp.byteMask, p.exp.byteMaskHi,
                                cmp.result, cmp.resultHi, cmp.fflags, cmp.maskResult, cmp.tag,
                                cmp.byteMask, cmp.byteMaskHi);
                        }
                        ++errors;
                    }
                    queue.pop_front();
                    ++checked;
                }
                stalled = false;
            } else if (valid) {
                stalled = true;
                stall_out = got;
            } else {
                stalled = false;
            }
        }
        flushes += flush;
#endif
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
#ifdef SCALAR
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
            cur_op = op; cur_sew = sew; cur_shape = shape; cur_rm = rm; cur_idx = i;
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
    if (!queue.empty()) {
        std::fprintf(stderr, "Drain finished with %zu unreturned transactions\n", queue.size());
        ++errors;
    }
    std::fprintf(stderr, "issued=%d returned=%d checked=%d cycles=%d stalls=%d flushes=%d errors=%d\n",
                 issued, returned, checked, cycle, stalls, flushes, errors);
    return (errors == 0 && checked > 0 && (flushes || returned == issued)) ? 0 : 1;
}
