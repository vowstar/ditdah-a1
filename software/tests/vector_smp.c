/* SPDX-FileCopyrightText: 2026 Huang Rui <vowstar@gmail.com> */
/* SPDX-License-Identifier: MIT */
#include <stdint.h>
#include <stddef.h>
#include <riscv_vector.h>

extern void console_putc(int character);

#ifndef DITDAH_HART_COUNT
#define DITDAH_HART_COUNT 1
#endif

static volatile uint32_t pt_ready __attribute__((aligned(64))) = 0;
static volatile uint32_t done_count __attribute__((aligned(64))) = 0;
static uint64_t pt_root[512] __attribute__((aligned(4096)));
static uint64_t pt_ram_l1[512] __attribute__((aligned(4096)));
static uint64_t pt_ram_l0[512] __attribute__((aligned(4096)));

/* Per-hart cacheline-aligned scratch & coherent shared signature buffers */
static uint32_t shared_sigs[16][16] __attribute__((aligned(64)));
static uint32_t priv_in[16][16] __attribute__((aligned(64)));
static uint32_t priv_out[16][16] __attribute__((aligned(64)));
static float priv_fx[16][16] __attribute__((aligned(64)));
static float priv_fy[16][16] __attribute__((aligned(64)));
static _Float16 priv_f16[16][16] __attribute__((aligned(64)));
static double priv_f64[16][16] __attribute__((aligned(64)));
static uint8_t ctx_save[16][2048] __attribute__((aligned(64)));

static void put_text(const char *s) {
    while (*s) console_putc(*s++);
}

static uint32_t expected_lane(uint32_t hart, uint32_t i) {
    uint32_t x = 0x13579bdfu ^ ((hart + 1u) * 0x01010101u) ^ (i * 0x04030201u);
    /* vrev8 */
    uint32_t rev = ((x & 0xffu) << 24) | ((x & 0xff00u) << 8) |
                   ((x >> 8) & 0xff00u) | ((x >> 24) & 0xffu);
    /* vrol by 5 */
    uint32_t rot = (rev << 5) | (rev >> 27);
    /* vadd with (hart * 17 + i) */
    return rot + (hart * 17u + i);
}

static void setup_sv39_tables(void) {
    /* Map 0x10000000 (console, 1 GiB megapage at VPN[2]=0, VPN[1]=0? No: 0x10000000 >> 30 == 0!) */
    /* Map 1 GiB gigapage for 0x00000000..0x3fffffff (covers console 0x10000000 & local interrupts) */
    pt_root[0] = ((0x00000000UL >> 12) << 10) | 0xCFUL;
    /* Map 0x80000000..0x8007ffff (512 KiB RAM, 128 x 4 KiB pages) via 3-level Sv39 tables */
    pt_root[2] = (((uint64_t)(uintptr_t)pt_ram_l1 >> 12) << 10) | 0x01UL;
    pt_ram_l1[0] = (((uint64_t)(uintptr_t)pt_ram_l0 >> 12) << 10) | 0x01UL;
    for (uint64_t p = 0; p < 128; ++p) {
        uint64_t pa = 0x80000000UL + (p << 12);
        pt_ram_l0[p] = ((pa >> 12) << 10) | 0xCFUL;
    }
    __asm__ volatile ("fence rw, rw" ::: "memory");
    __atomic_store_n(&pt_ready, 1u, __ATOMIC_RELEASE);
}

int main(void) {
    unsigned long hart;
    __asm__ volatile ("csrr %0, mhartid" : "=r"(hart));

    /* Enable mstatus.VS = Initial (01 << 9) and mstatus.FS = Initial (01 << 13) */
    __asm__ volatile ("csrs mstatus, %0" :: "r"((1UL << 9) | (1UL << 13)));

    /* Configure PMP0 TOR RWX over full physical space */
    __asm__ volatile ("csrw pmpaddr0, %0; csrw pmpcfg0, %1" :: "r"(~0UL), "r"(0x0FUL));

    if (hart == 0) {
        setup_sv39_tables();
    } else {
        while (!__atomic_load_n(&pt_ready, __ATOMIC_ACQUIRE)) {}
    }

    /* Enable Sv39 translation for data accesses (MPRV=1, MPP=S) */
    uint64_t satp_val = (8UL << 60) | (((uint64_t)(uintptr_t)pt_root) >> 12);
    __asm__ volatile (
        "csrw satp, %0\n"
        "sfence.vma\n"
        "li t0, (3 << 11)\n"
        "csrc mstatus, t0\n"
        "li t0, (1 << 11) | (1 << 17)\n"
        "csrs mstatus, t0\n"
        :: "r"(satp_val) : "t0", "memory"
    );

    /* 1. Per-hart isolated V + Zvbb kernel (vrev8 + vrol + vadd) */
    for (uint32_t i = 0; i < 16; ++i) {
        priv_in[hart][i] = 0x13579bdfu ^ (((uint32_t)hart + 1u) * 0x01010101u) ^ (i * 0x04030201u);
    }
    size_t n = 16;
    size_t off = 0;
    while (off < n) {
        size_t vl = __riscv_vsetvl_e32m1(n - off);
        vuint32m1_t v = __riscv_vle32_v_u32m1(&priv_in[hart][off], vl);
        vuint32m1_t rev = __riscv_vrev8_v_u32m1(v, vl);
        vuint32m1_t rot = __riscv_vrol_vx_u32m1(rev, 5, vl);
        vuint32m1_t idx = __riscv_vid_v_u32m1(vl);
        vuint32m1_t delta = __riscv_vadd_vx_u32m1(idx, (uint32_t)(hart * 17u + off), vl);
        vuint32m1_t res = __riscv_vadd_vv_u32m1(rot, delta, vl);
        __riscv_vse32_v_u32m1(&priv_out[hart][off], res, vl);
        /* Publish into coherent shared_sigs[hart] (dirty WB D$ line!) */
#ifdef DITDAH_NEG_CORRUPT_SHARED
        if (hart == 0)
#endif
        __riscv_vse32_v_u32m1(&shared_sigs[hart][off], res, vl);
        off += vl;
    }

    /* 2. Per-hart FP32 SAXPY + Zvfhmin FP32->FP16->FP32->FP64 roundtrip */
    for (uint32_t i = 0; i < 16; ++i) {
        priv_fx[hart][i] = (float)(i + hart) * 0.5f;
        priv_fy[hart][i] = (float)(i + 1u) * 0.25f;
    }
    off = 0;
    while (off < n) {
        size_t vl = __riscv_vsetvl_e16m1(n - off);
        vfloat32m2_t vx = __riscv_vle32_v_f32m2(&priv_fx[hart][off], vl);
        vfloat32m2_t vy = __riscv_vle32_v_f32m2(&priv_fy[hart][off], vl);
        vfloat32m2_t mac = __riscv_vfmacc_vf_f32m2(vy, 2.0f, vx, vl);
        vfloat16m1_t h16 = __riscv_vfncvt_f_f_w_f16m1(mac, vl);
        __riscv_vse16_v_f16m1(&priv_f16[hart][off], h16, vl);
        vfloat16m1_t h16_ld = __riscv_vle16_v_f16m1(&priv_f16[hart][off], vl);
        vfloat32m2_t back32 = __riscv_vfwcvt_f_f_v_f32m2(h16_ld, vl);
        vfloat64m4_t back64 = __riscv_vfwcvt_f_f_v_f64m4(back32, vl);
        __riscv_vse64_v_f64m4(&priv_f64[hart][off], back64, vl);
        off += vl;
    }
    for (uint32_t i = 0; i < 16; ++i) {
        double exp = (double)((float)(i + 1u) * 0.25f + 2.0f * (float)(i + hart) * 0.5f);
        if (priv_f64[hart][i] != exp) return 2;
    }

    /* 3. Per-hart whole-register VRF save/clobber/restore isolation check */
    uint64_t vlenb = 0;
    __asm__ volatile ("csrr %0, vlenb" : "=r"(vlenb));
    if (vlenb * 32UL <= sizeof(ctx_save[0])) {
        uint8_t *slot = ctx_save[hart];
        uint32_t before = 0, after = 0;
        __asm__ volatile (
            "vsetivli t0, 4, e32, m1, ta, ma\n"
            "vle32.v v4, (%2)\n"
            "vmv.x.s %0, v4\n"
            "vs8r.v v0, (%3)\n"
            "vsetivli t0, 4, e32, m1, ta, ma\n"
            "vmv.v.i v4, -1\n"
            "vl8r.v v0, (%3)\n"
            "vsetivli t0, 4, e32, m1, ta, ma\n"
            "vmv.x.s %1, v4\n"
            : "=r"(before), "=r"(after)
            : "r"(priv_out[hart]), "r"(slot)
            : "t0", "memory"
        );
        if (before != after || after != expected_lane((uint32_t)hart, 0u)) return 3;
    }

    /* 4. Barrier: publish dirty WB D$ vector stores across all harts */
    __asm__ volatile ("fence rw, rw" ::: "memory");
    __atomic_fetch_add(&done_count, 1u, __ATOMIC_ACQ_REL);
    while (__atomic_load_n(&done_count, __ATOMIC_ACQUIRE) < (uint32_t)DITDAH_HART_COUNT) {}
    __asm__ volatile ("fence rw, rw" ::: "memory");

    /* 5. Hart 0 reads ALL harts' coherent vector stores via vle32.v + vredxor.vs */
    if (hart == 0) {
        for (uint32_t h = 0; h < (uint32_t)DITDAH_HART_COUNT; ++h) {
            uint32_t exp_xor = 0;
            for (uint32_t i = 0; i < 16; ++i) {
                if (shared_sigs[h][i] != expected_lane(h, i)) return 4;
                exp_xor ^= expected_lane(h, i);
            }
            uint32_t got_xor = 0;
            size_t o = 0;
            vuint32m1_t acc = __riscv_vmv_v_x_u32m1(0u, 1);
            while (o < 16) {
                size_t vl = __riscv_vsetvl_e32m1(16 - o);
                vuint32m1_t v = __riscv_vle32_v_u32m1(&shared_sigs[h][o], vl);
                acc = __riscv_vredxor_vs_u32m1_u32m1(v, acc, vl);
                o += vl;
            }
            got_xor = __riscv_vmv_x_s_u32m1_u32(acc);
            if (got_xor != exp_xor) return 5;
        }
    }

    /* Emit per-hart console witness */
    static const char hex[] = "0123456789abcdef";
    console_putc('H');
    console_putc(hex[hart & 0xf]);
    console_putc('V');
    console_putc('\n');
    if (hart == 0) {
        put_text("SMP VECTOR OK\n");
    }
    return 0;
}
