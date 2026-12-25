/* SPDX-FileCopyrightText: 2026 Huang Rui <vowstar@gmail.com> */
/* SPDX-License-Identifier: MIT */
.option norvc
.option norelax
#if __riscv_flen == 64
#define FP_WRITE_WORD (0xf2000053 | (7<<15))
#define FP_FROM fmv.x.d
#define FP_TO fmv.d.x
#define FP_LOAD fld
#define FP_STORE fsd
#define FP_MEMORY_FUNCTION 3
#define FP_VALUE 0x3ff0000000000000
#elif __riscv_flen == 32
#define FP_WRITE_WORD (0xf0000053 | (7<<15))
#define FP_FROM fmv.x.w
#define FP_TO fmv.w.x
#define FP_LOAD flw
#define FP_STORE fsw
#define FP_MEMORY_FUNCTION 2
#define FP_VALUE 0x3f800000
#endif
.macro expect_instruction word
    la s0, 777f
    li t1, 0x55
777:
    .word \word
    bne s0, zero, .Lfail
.endm
.macro machine_service operation
    li t6, \operation
    li s1, 22
    expect_instruction 0x22000073
.endm
#ifdef __riscv_zicntr
.macro counter_read address, expected=0
    andi t0, s4, 1
    li s1, 2
    beq t0, zero, 994f
    li s1, 22
    andi t0, s4, 2
    beq t0, zero, 994f
    bne s5, zero, 995f
    andi t0, s4, 4
    beq t0, zero, 994f
995:
    csrr t1, \address
.if \expected
    li t2, \expected
    bne t1, t2, .Lfail
.endif
    j 996f
994:
    expect_instruction ((\address<<20) | 0x2373)
996:
.endm
#endif
.macro state_read address, control, supervisor
    li s1, 2
    andi t0, s2, \control
    beq t0, zero, 991f
    li s1, 22
.if \supervisor && (\address < 0x600)
    andi t0, s3, \control
    bne t0, zero, 992f
.endif
991:
    expect_instruction ((\address<<20) | 0x2373)
    j 993f
992:
    csrr t1, \address
    bne t1, zero, .Lfail
993:
.endm
.macro pte table, index, target, flags
    la t0, \target
    srli t0, t0, 2
    ori t0, t0, \flags
    la t1, \table
    sd t0, (8*\index)(t1)
.endm
.macro guest_load encoding, expected
    .word \encoding | (5<<15) | (6<<7)
    li t2, \expected
    bne t1, t2, .Lfail
.endm
.macro guest_store encoding, value, expected
    li t3, \value
    .word \encoding | (5<<15) | (28<<20)
    guest_load 0x6c004073, \expected
.endm
#if DITDAH_SSNPM
.macro pointer_fault encoding, store=0, physical=0
    li s1, (5+2*\store)
.if !\physical
    andi t2, a2, 2
    beq t2, zero, 991f
    li s1, (21+2*\store)
991:
    andi t2, a2, 1
    beq t2, zero, 992f
    li s1, (13+2*\store)
992:
.endif
    expect_instruction \encoding
.endm
.macro pointer_denied_instruction encoding, store=0, physical=0
.if \physical
    li t4, 0xaa00000000000000
    or t4, t0, t4
.endif
    pointer_fault \encoding, \store, \physical
.endm
.macro pointer_denied_access guest=0, base=5, physical=0
.if \guest
    pointer_denied_instruction (0x6c004073 | (\base<<15) | (6<<7)), 0, \physical
    pointer_denied_instruction (0x6e004073 | (\base<<15) | (28<<20)), 1, \physical
.else
    pointer_denied_instruction ((\base<<15) | (3<<12) | (6<<7) | 3), 0, \physical
    pointer_denied_instruction ((28<<20) | (\base<<15) | (3<<12) | 0x23), 1, \physical
#ifdef __riscv_atomic
    pointer_denied_instruction ((\base<<15) | (3<<12) | (6<<7) | 0x2f), 1, \physical
#endif
#if __riscv_flen
    li t2, FP_VALUE
    FP_TO f1, t2
    pointer_denied_instruction ((\base<<15) | (FP_MEMORY_FUNCTION<<12) | (1<<7) | 7), 0, \physical
    FP_FROM t1, f1
    li t2, FP_VALUE
    bne t1, t2, .Lfail
    pointer_denied_instruction ((1<<20) | (\base<<15) | (FP_MEMORY_FUNCTION<<12) | 0x27), 1, \physical
#endif
#ifdef __riscv_zicbom
    pointer_denied_instruction (0x0010200f | (\base<<15)), 1, \physical
#endif
#ifdef __riscv_zicboz
    pointer_denied_instruction (0x0040200f | (\base<<15)), 1, \physical
#endif
.endif
.endm
.macro pointer_protection guest=0
    sd t0, 24(sp)
.if \guest
    bne s5, zero, 991f
    li t6, 25
    li s1, 9
    expect_instruction 0x73
.else
    machine_service 25
.endif
    slli t0, t0, 7
    srli t0, t0, 7
    pointer_denied_access \guest, 29, 1
.if \guest
    li t6, 26
    li s1, 9
    expect_instruction 0x73
.else
    machine_service 26
.endif
991:
    ld t0, 48(sp)
    beq a2, zero, 992f
    ld t4, 64(sp)
#ifdef __riscv_zicboz
    srli t4, t4, 6
#else
    srli t4, t4, 3
#endif
    addi t4, t4, 2
    slli t4, t4, 12
    add t0, t0, t4
    j 993f
992:
    li t0, 0x18000000
    ld t4, 64(sp)
    add t0, t0, t4
993:
    pointer_denied_access \guest, 29, 1
    ld t0, 24(sp)
.endm
.macro pointer_warl_read address, shift
    csrr t3, \address
    srli t3, t3, \shift
    li t4, 2
    beq t3, t4, 994f
    bne t3, zero, .Lfail
994:
    andi t4, t5, 1
    bne t4, zero, 995f
    bne t3, t5, .Lfail
995:
.endm
.macro pointer_bad_address encoding
    sd t0, 24(sp)
    li t4, 0xabffffffc0000000
    li t0, 0x01ffffffc0000000
    andi t2, a2, 1
    beq t2, zero, 991f
    li t0, -0x40000000
991:
    pointer_fault \encoding
    ld t0, 24(sp)
.endm
#if defined(__riscv_zicbom) || defined(__riscv_zicboz)
.macro cache_environment address, shift, restore=0
    li t4, 0xf0
    csrc \address, t4
.if \restore
    srli t4, s6, \shift
    andi t4, t4, 0xf0
.else
    srli t4, s4, \shift
    andi t4, t4, 1
    neg t4, t4
    and t4, t4, a0
    or t4, t4, t3
.endif
    csrs \address, t4
.endm
.macro cache_service
    li t2, 2
    bne s5, t2, 881f
    li t6, 27
    li s1, 9
    expect_instruction 0x73
    j 882f
881:
    machine_service 27
882:
.endm
.macro cache_permission encoding, field
    li a0, \field
    li s4, 0
991:
    mv t5, s4
    cache_service
    li s1, 2
    andi t2, s4, 1
    beq t2, zero, 996f
    li t2, 2
    beq s5, t2, 995f
    li s1, 22
    andi t2, s4, 2
    beq t2, zero, 996f
    bne s5, zero, 995f
    andi t2, s4, 4
    beq t2, zero, 996f
995:
    li s1, 0
996:
    li s0, 0
    beq s1, zero, 997f
    la s0, 997f
    li t1, 0x55
997:
    .word \encoding | (5<<15)
    bne s0, zero, .Lfail
.if (\encoding >> 20) == 4
    bne s1, zero, 998f
    ld t1, 0(t0)
    bne t1, zero, .Lfail
    sd a1, 0(t0)
998:
.endif
    ld t1, 0(t0)
    bne t1, a1, .Lfail
    addi s4, s4, 1
    sltiu t2, s4, 8
    bne t2, zero, 991b
.endm
#endif
#endif
.macro wait_interrupt
    li t2, 1024
778:
    bne s6, zero, 779f
    addi t2, t2, -1
    bne t2, zero, 778b
    j .Lfail
779:
    li t2, 1
    bne s6, t2, .Lfail
.endm
.section .text,"ax",@progbits
.globl main
main:
    addi sp, sp, -128
    sd s0, 64(sp)
    sd s1, 72(sp)
    sd s2, 80(sp)
    sd s3, 88(sp)
    sd s4, 96(sp)
    sd s5, 104(sp)
    sd s6, 112(sp)
    li s0, 0
    sd ra, 0(sp)
    csrr t0, mscratch
    sd t0, 56(sp)
    csrw mscratch, sp
    csrr t0, mhartid
#if DITDAH_SSNPM && defined(__riscv_zicboz)
    slli t0, t0, 6
#else
    slli t0, t0, 3
#endif
    sd t0, 32(sp)
    csrr a4, mstatus
    csrr a7, mtvec
    li a5, 0
    li a2, 0
    li a6, 3
    la t0, .Lmachine_trap
    csrw mtvec, t0
    li t0, -1
    csrw pmpaddr0, t0
    li t0, 31
    csrw pmpcfg0, t0
    pte .Lg_root0, 1, .Ldata_l1_0, 1
    pte .Lg_root1, 1, .Ldata_l1_1, 1
    pte .Ldata_l1_0, 0, .Ldata_l0_0, 1
    pte .Ldata_l1_1, 0, .Ldata_l0_1, 1
    pte .Ldata_l0_0, 0, .Lpayload_0, 0xdf
    pte .Ldata_l0_1, 0, .Lpayload_1, 0xdf
    pte .Ldata_l0_0, 1, .Lpayload_0, 0xd9
    pte .Ldata_l0_1, 1, .Lpayload_1, 0xd9
#if DITDAH_SSNPM
    csrr t2, mhartid
    addi t2, t2, 2
    slli t2, t2, 3
    li t0, 0x060000df
    la t1, .Ldata_l0_0
    add t1, t1, t2
    sd t0, 0(t1)
    la t1, .Ldata_l0_1
    add t1, t1, t2
    sd t0, 0(t1)
#endif
    pte .Lvs_root0, 5, .Ldata_l1_0, 1
    pte .Lvs_root1, 5, .Ldata_l1_1, 1
    li t0, 0x200000df
    la t1, .Lg_root0
    sd t0, 16(t1)
    la t1, .Lg_root1
    sd t0, 16(t1)
    la t1, .Lvs_root0
    li t2, 4096
    li t3, 3
.Lmap_vs:
    li t0, 0x200000df
    sd t0, 8(t1)
    andi t0, t0, -17
    sd t0, 16(t1)
    li t0, 0x300000cf
    sd t0, 24(t1)
    add t1, t1, t2
    addi t3, t3, -1
    bne t3, zero, .Lmap_vs
    li t0, 0x100000df
    la t1, .Lvs_root2
    sd t0, 40(t1)
    li t0, 0x100000d9
    sd t0, 48(t1)
    csrr t0, mhartid
    addi t0, t0, 256
    ld t2, 32(sp)
    la t1, .Lpayload_0
    add t1, t1, t2
    sd t0, 0(t1)
    addi t0, t0, 256
    la t1, .Lpayload_1
    add t1, t1, t2
    sd t0, 0(t1)
    fence rw, rw
#if DITDAH_SSNPM && (defined(__riscv_zicbom) || defined(__riscv_zicboz))
    csrw 0x30a, zero
    csrw 0x60a, zero
    csrw 0x10a, zero
#ifdef __riscv_zicbom
    cbo.inval 0(t1)
    cbo.clean 0(t1)
    cbo.flush 0(t1)
#endif
#ifdef __riscv_zicboz
    ld t3, 0(t1)
    cbo.zero 0(t1)
    sd t3, 0(t1)
#endif
#endif
    li t0, 256
    csrw 0x600, t0
    li t0, 0x1800
    csrc mstatus, t0
    li t0, 0x20000
    csrs mstatus, t0
    la t0, .Lpayload_0
    add t0, t0, t2
    .word 0x6c004073 | (5<<15) | (6<<7)
    csrr t2, mhartid
    addi t2, t2, 256
    bne t1, t2, .Lfail
    li t0, 0x20000
    csrc mstatus, t0
    li t0, (0x70b524 | (DITDAH_SSNPM * 0x800080))
    csrw medeleg, t0
    csrr t0, mideleg
    li t1, 0x1444
    bne t0, t1, .Lfail
    csrw mideleg, zero
    csrr t0, mideleg
    bne t0, t1, .Lfail
    li t0, -1
    csrw mideleg, t0
    csrr t0, mideleg
#if DITDAH_HPM_COUNTERS
    li t2, 0x3666
#else
    li t2, 0x1666
#endif
    bne t0, t2, .Lfail
    csrw mideleg, zero
    csrr t0, mideleg
    bne t0, t1, .Lfail
    li t0, 256
    csrw 0x602, t0
    li t0, 93
    csrw sscratch, t0
    la t0, .Lhost_trap
    csrw stvec, t0
    la t0, .Lguest_trap
    csrw 0x205, t0
    la t0, .Lenter
    csrw mepc, t0
    li t0, 0x800
    csrw mstatus, t0
    mret
.Lenter:
    call .Lstate_host
    call .Lroots
#if DITDAH_SSNPM
    li t0, 3
    bne a6, t0, 1f
    call .Lpointer_runtime
1:
#endif
    call .Lguest_memory
    csrw 0x240, a6
    li t0, 3
    bne a2, t0, .Lretry
    li t0, 2
    bne a6, t0, .Lretry
    li t0, 0x8000000000100000
    csrw 0x280, t0
    .word 0x22000073
.Lretry:
    li t0, 0x40000
    csrw 0x200, t0
    la t0, .Lguest
    csrw sepc, t0
    li t0, 0x180
    csrw 0x600, t0
    li t0, 256
#if __riscv_flen
    li t0, 0x2100
#endif
    csrw sstatus, t0
    sret
.Lstate_host:
    andi s2, a2, 1
    li t0, 3
    beq a6, t0, .Lstate_parent
    li s2, 2
    li t0, 2
    beq a6, t0, .Lstate_parent
    li s2, 3
.Lstate_parent:
    and s3, a2, s2
    andi t0, s2, 2
    bne t0, zero, .Lstate_child
    srli s3, a2, 1
    and s3, s3, s2
.Lstate_child:
    slli t5, s2, 62
    slli t6, s3, 62
    li s1, 9
    expect_instruction 0x73
    andi t0, s2, 2
    beq t0, zero, .Lstate_host_denied
    slli t5, s3, 62
    csrw 0x60c, t5
    csrr t1, 0x60c
    bne t1, t5, .Lfail
    andi t5, s3, 2
    slli t5, t5, 62
.irp n,1,2,3
    csrw (0x60c+\n), t5
    csrr t1, (0x60c+\n)
    bne t1, t5, .Lfail
.endr
.irp n,0,1,2,3
    csrr t1, (0x10c+\n)
    bne t1, zero, .Lfail
.endr
    j .Lstate_host_env
.Lstate_host_denied:
    li s1, 2
.irp n,0,1,2,3
    expect_instruction (((0x60c+\n)<<20) | 0x2373)
    expect_instruction (((0x10c+\n)<<20) | 0x2373)
.endr
.Lstate_host_env:
    andi t0, s2, 1
    beq t0, zero, .Lstate_host_env_denied
    csrw 0x60a, zero
    csrw 0x10a, zero
    csrr t1, 0x60a
    bne t1, zero, .Lfail
    csrr t1, 0x10a
    bne t1, zero, .Lfail
    ret
.Lstate_host_env_denied:
    li s1, 2
    expect_instruction ((0x60a<<20) | 0x2373)
    expect_instruction ((0x10a<<20) | 0x2373)
    ret
.Lstate_guest:
.irp n,0,1,2,3
    state_read (0x10c+\n), 2, 1
    state_read (0x60c+\n), 2, 1
.endr
    state_read 0x10a, 1, 1
    state_read 0x60a, 1, 1
    li s1, 2
    expect_instruction ((0x30c<<20) | 0x2373)
    ret
.Lstate_user:
    li t5, 0x200000
    machine_service 17
    li s1, 2
    expect_instruction 0x10500073
    li t5, 0
    machine_service 17
    li s1, 22
    expect_instruction 0x10500073
.irp n,0,1,2,3
    state_read (0x10c+\n), 2, 0
    state_read (0x60c+\n), 2, 0
.endr
    state_read 0x10a, 1, 0
    state_read 0x60a, 1, 0
    li s1, 2
    expect_instruction ((0x30c<<20) | 0x2373)
    ret
.Linterrupt_guest:
    li t5, 0x200000
    li t6, 6
    li s1, 10
    expect_instruction 0x73
    li t5, 0x200000
    machine_service 17
    li s1, 2
    expect_instruction 0x10500073
    li t5, 0
    machine_service 17
    li s1, 22
    expect_instruction 0x10500073
    li t5, 0
    li t6, 6
    li s1, 10
    expect_instruction 0x73
    li s4, 2
.Linterrupt_source:
    li s5, 1
    sll s5, s5, s4
    li s6, 0
    mv t5, s5
    li t6, 3
    li s1, 10
    expect_instruction 0x73
    wait_interrupt
    csrr t0, sie
    bne t0, zero, .Lfail
    csrr t0, sip
    bne t0, zero, .Lfail
    li s6, 0
    mv t5, s5
    li t6, 4
    li s1, 10
    expect_instruction 0x73
    srli t2, s5, 1
    csrr t0, sie
    bne t0, t2, .Lfail
    csrr t0, sip
    bne t0, t2, .Lfail
    li t0, 2
    bne s4, t0, .Linterrupt_wakeup
    csrc sip, t0
    csrr t0, sip
    bne t0, zero, .Lfail
    li t0, 2
    csrs sip, t0
.Linterrupt_wakeup:
    wfi
    bne s6, zero, .Lfail
    li t0, 2
    csrs sstatus, t0
    wait_interrupt
    li t0, 2
    csrc sstatus, t0
    csrw sie, zero
    addi s4, s4, 4
    sltiu t0, s4, 11
    bne t0, zero, .Linterrupt_source
    ret
#ifdef __riscv_zicntr
.Lcounter_runtime:
    li t0, 3
    bne a6, t0, .Lcounter_return
    bne a2, zero, .Lcounter_timer
    li s4, 0
.Lcounter_permissions:
    mv t5, s4
    machine_service 16
    counter_read 0xc00, 0x1122
    li s1, 2
    expect_instruction ((0xc00<<20) | 0x1073)
    counter_read 0xc01
    counter_read 0xc02, 0x3344
#if DITDAH_HPM_COUNTERS
    counter_read 0xc03, 0x5566
    beq s5, zero, .Lcounter_overflow_denied
    csrr t1, 0xda0
    andi t0, s4, 3
    li t2, 3
    xor t0, t0, t2
    seqz t0, t0
    slli t0, t0, 3
    bne t1, t0, .Lfail
    j .Lcounter_permissions_next
.Lcounter_overflow_denied:
    li s1, 22
    expect_instruction ((0xda0<<20) | 0x2373)
.Lcounter_permissions_next:
#endif
    addi s4, s4, 1
    sltiu t0, s4, 8
    bne t0, zero, .Lcounter_permissions
#if DITDAH_HPM_COUNTERS
    li s4, 58
.Lcounter_filter:
    li s6, 1
.Lcounter_event:
    li t5, 1
    sll t5, t5, s4
    or t5, t5, s6
    machine_service 19
    csrr t0, 0xc03
    li t2, 7
    addi t2, t2, 1
    csrr t1, 0xc03
    li t2, 58
    add t2, t2, s5
    bne s4, t2, .Lcounter_advances
    bne t0, t1, .Lfail
    j .Lcounter_event_next
.Lcounter_advances:
    bgeu t0, t1, .Lfail
.Lcounter_event_next:
    addi s6, s6, 1
    sltiu t0, s6, 3
    bne t0, zero, .Lcounter_event
    addi s4, s4, 1
    sltiu t0, s4, 63
    bne t0, zero, .Lcounter_filter
    li s4, 13
    li s6, 0
    machine_service 22
    wait_interrupt
#endif
#if DITDAH_SSTC
    li s4, 0
.Ltimer_permissions:
    mv t5, s4
    machine_service 18
    andi t0, s4, 3
    li t2, 3
    li s1, 2
    bne t0, t2, .Ltimer_denied
    li s1, 22
    beq s5, zero, .Ltimer_denied
    li t2, 15
    bne s4, t2, .Ltimer_denied
    csrr t1, 0x14d
    bne t1, zero, .Lfail
    li t0, -1
    csrw 0x14d, t0
    li t5, -1
    j .Ltimer_check
.Ltimer_denied:
    expect_instruction ((0x14d<<20) | 0x2373)
    li t0, -1
    expect_instruction ((0x14d<<20) | (5<<15) | 0x1073)
    li t5, 0
.Ltimer_check:
    machine_service 20
    addi s4, s4, 1
    sltiu t0, s4, 16
    bne t0, zero, .Ltimer_permissions
#endif
.Lcounter_timer:
#if DITDAH_SSTC
    beq s5, zero, .Lcounter_return
    li t5, 15
    machine_service 18
    csrr t0, time
    srli t1, t0, 32
    bne t1, zero, .Lfail
    li t0, 2
    csrc sstatus, t0
    li s4, 6
    li s5, 0
    li s6, 0
    machine_service 21
    wfi
    li t0, 2
    csrs sstatus, t0
    wait_interrupt
    li t0, 2
    csrc sstatus, t0
    csrw sie, zero
#endif
.Lcounter_return:
    ret
#endif
#if __riscv_flen
.Lfloating_guest:
    bne a2, zero, .Lfloating_memory
    li t0, 3
    bne a6, t0, .Lfloating_memory
    li t0, 0x42000
    csrw sstatus, t0
    li s6, 1
    FP_TO f0, s6
    csrw fflags, zero
    li s4, 0
.Lfloating_host_state:
    li s5, 0
.Lfloating_guest_state:
    slli t5, s4, 13
    li t6, 1
    li s1, 10
    expect_instruction 0x73
    slli t0, s5, 13
    li t2, 0x40000
    or t0, t0, t2
    csrw sstatus, t0
    beq s4, zero, .Lfloating_denied
    beq s5, zero, .Lfloating_denied
    li t2, 2
    FP_TO f0, t2
    li s6, 2
    j .Lfloating_verify
.Lfloating_denied:
    li t2, 7
    li s1, 2
    expect_instruction FP_WRITE_WORD
    expect_instruction ((3<<20) | 0x2373)
.Lfloating_verify:
    li t5, 0x2000
    li t6, 1
    li s1, 10
    expect_instruction 0x73
    li t0, 0x42000
    csrw sstatus, t0
    FP_FROM t1, f0
    bne t1, s6, .Lfail
    csrr t1, fflags
    bne t1, zero, .Lfail
    addi s5, s5, 1
    sltiu t0, s5, 4
    bne t0, zero, .Lfloating_guest_state
    addi s4, s4, 1
    sltiu t0, s4, 4
    bne t0, zero, .Lfloating_host_state
    fmv.w.x f1, zero
    li t5, 0x2000
    li t6, 1
    li s1, 10
    expect_instruction 0x73
    li t0, 0x42000
    csrw sstatus, t0
    fdiv.s f0, f1, f1
    FP_FROM t1, f0
#if __riscv_flen == 64
    li t2, 0xffffffff7fc00000
#else
    li t2, 0x7fc00000
#endif
    bne t1, t2, .Lfail
    csrr t1, fflags
    li t2, 16
    bne t1, t2, .Lfail
    csrr t1, sstatus
    srli t2, t1, 63
    beq t2, zero, .Lfail
    srli t1, t1, 13
    andi t1, t1, 3
    li t2, 3
    bne t1, t2, .Lfail
    li t6, 2
    li s1, 10
    expect_instruction 0x73
.Lfloating_memory:
    li t0, 0x42000
    csrw sstatus, t0
    li t2, FP_VALUE
    FP_TO f0, t2
    FP_STORE f0, 8(sp)
    FP_LOAD f1, 8(sp)
    FP_FROM t1, f1
    bne t1, t2, .Lfail
    ret
#endif
.Lroots:
    li t3, 0x8000000000000000
    andi t0, a2, 2
    beq t0, zero, .Lg_bare
    andi t1, a6, 1
    slli t1, t1, 14
    la t0, .Lg_root0
    add t0, t0, t1
    srli t0, t0, 12
    or t0, t0, t3
    csrw 0x680, t0
    j .Lvs_root
.Lg_bare:
    csrw 0x680, zero
.Lvs_root:
    li a3, 0
    andi t0, a2, 1
    beq t0, zero, .Lvs_bare
    li a3, 0x40000000
    andi t1, a6, 1
    andi t0, a2, 2
    beq t0, zero, .Lvs_select
    li t1, 2
.Lvs_select:
    slli t1, t1, 12
    la t0, .Lvs_root0
    add t0, t0, t1
    srli t0, t0, 12
    or t0, t0, t3
    csrw 0x280, t0
    j .Lroot_fence
.Lvs_bare:
    csrw 0x280, zero
.Lroot_fence:
    .word 0x62000073
    .word 0x22000073
    andi t1, a6, 1
    slli t1, t1, 12
    la t0, .Lpayload_0
    add t0, t0, t1
    ld t2, 32(sp)
    add t0, t0, t2
    ld t1, 0(t0)
    sd t1, 24(sp)
    andi t1, a6, 1
    xori t1, t1, 1
    slli t1, t1, 12
    la t3, .Lpayload_0
    add t3, t3, t1
    add t3, t3, t2
    sd t3, 40(sp)
    ld t1, 0(t3)
    sd t1, 48(sp)
    andi t1, a2, 1
    beq t1, zero, .Ldata_g
    li t0, 0x140000000
    add t0, t0, t2
    j .Ldata_address
.Ldata_g:
    andi t1, a2, 2
    beq t1, zero, .Ldata_address
    li t0, 0x40000000
    add t0, t0, t2
.Ldata_address:
    sd t0, 16(sp)
    li a0, 5
    li a1, 0xc0000000
    andi t0, a2, 2
    beq t0, zero, .Lfault_vs
    li a0, 21
    ret
.Lfault_vs:
    andi t0, a2, 1
    beq t0, zero, .Lroots_done
    li a0, 13
    li a1, 0x100000000
.Lroots_done:
    ret
.Lguest_memory:
    li t0, 0x40000
    csrw 0x200, t0
    csrw 0x600, zero
    ld t0, 16(sp)
    guest_store 0x6e004073, 0, 0
    guest_store 0x62004073, 0x80, 0x80
    guest_store 0x66004073, 0x8880, 0x8880
    guest_store 0x6a004073, 0xaa998880, 0xaa998880
    guest_store 0x6e004073, 0x88776655aa998880, 0x88776655aa998880
    guest_load 0x60004073, -128
    guest_load 0x60104073, 128
    guest_load 0x64004073, -30592
    guest_load 0x64104073, 0x8880
    guest_load 0x68004073, -1432778624
    guest_load 0x68104073, 0xaa998880
    guest_load 0x6c004073, 0x88776655aa998880
    guest_load 0x64304073, 0x8880
    guest_load 0x68304073, 0xaa998880
    li t2, 256
    csrw 0x600, t2
    guest_load 0x6c004073, 0x88776655aa998880
    csrw 0x600, zero
    beq a2, zero, .Lguest_restore
    li t2, 4096
    add t4, t0, t2
    li t2, 3
    bne a2, t2, .Lexecute_alias
    li t4, 0x180001000
    ld t2, 32(sp)
    add t4, t4, t2
.Lexecute_alias:
    .word 0x64304073 | (29<<15) | (6<<7)
    li t2, 0x8880
    bne t1, t2, .Lfail
    .word 0x68304073 | (29<<15) | (6<<7)
    li t2, 0xaa998880
    bne t1, t2, .Lfail
    li t1, 0x55
.Lexecute_alias_denied:
    .word 0x6c004073 | (29<<15) | (6<<7)
    j .Lfail
.Lguest_restore:
    ld t0, 16(sp)
    ld t3, 24(sp)
    .word 0x6e004073 | (5<<15) | (28<<20)
    li t2, 512
    csrw 0x600, t2
    csrw sstatus, zero
    la t2, .Lhost_user
    csrw sepc, t2
    sret
.Lhost_user:
    .word 0x6c004073 | (5<<15) | (6<<7)
.Lhost_user_ecall:
    ecall
    j .Lfail
.Lhost_user_denied_setup:
    ld t0, 16(sp)
    li t1, 0x55
.Lhost_user_denied:
    .word 0x6c004073 | (5<<15) | (6<<7)
    j .Lfail
.Lguest_memory_done:
    ret
#if DITDAH_SSNPM
.Lpointer_runtime:
    addi sp, sp, -32
    sd ra, 0(sp)
    sd a0, 8(sp)
    sd a1, 16(sp)
    li t5, -1
    li t6, 23
    li s1, 9
    expect_instruction 0x73
    li s5, 0
.Lpointer_origin:
    li s4, 0
.Lpointer_control:
    mv t5, s4
    li t6, 23
    li s1, 9
    expect_instruction 0x73
    andi t2, s4, 1
    srli s6, s4, 1
    andi s6, s6, 1
    xor s6, s6, s5
    beq t2, zero, 1f
    srli s6, s4, 2
    andi s6, s6, 1
1:
    srli t2, s4, 3
    beq t2, zero, 2f
    li s6, 0
2:
    ld t0, 48(sp)
    li t2, 0xaa00000000000000
    or t0, t0, t2
    beq s5, zero, .Lpointer_probe
    li t2, 256
    csrc sstatus, t2
    la t2, .Lpointer_probe
    csrw sepc, t2
    sret
.Lpointer_probe:
    beq s6, zero, .Lpointer_denied
    .word 0x6c004073 | (5<<15) | (6<<7)
    ld t2, 56(sp)
    bne t1, t2, .Lfail
    li t3, 0x88776655aa998880
    .word 0x6e004073 | (5<<15) | (28<<20)
    guest_load 0x6c004073, 0x88776655aa998880
#if DITDAH_MISALIGNED
    addi t4, t0, 1
    .word 0x68104073 | (29<<15) | (6<<7)
    li t2, 0x55aa9988
    bne t1, t2, .Lfail
#endif
    ld t3, 56(sp)
    .word 0x6e004073 | (5<<15) | (28<<20)
    pointer_bad_address (0x6c004073 | (29<<15) | (6<<7))
    andi t2, s4, 1
    bne t2, zero, 1f
    slli t2, s5, 1
    xori t2, t2, 2
    j 2f
1:
    li t2, 5
2:
    bne s4, t2, 3f
    pointer_protection 1
3:
    j .Lpointer_execute
.Lpointer_denied:
    pointer_denied_access 1
.Lpointer_execute:
    pointer_fault (0x68304073 | (5<<15) | (6<<7))
    slli t4, t0, 7
    srli t4, t4, 7
    .word 0x6c004073 | (29<<15) | (6<<7)
    ld t2, 56(sp)
    bne t1, t2, .Lfail
    beq s5, zero, .Lpointer_next
.Lpointer_user_exit:
    ecall
    j .Lfail
.Lpointer_next:
    addi s4, s4, 1
    sltiu t2, s4, 32
    bne t2, zero, .Lpointer_control
    xori s5, s5, 1
    bne s5, zero, .Lpointer_origin
    li t5, -1
    li t6, 23
    li s1, 9
    expect_instruction 0x73
#if defined(__riscv_zicbom) || defined(__riscv_zicboz)
    li s5, 2
    call .Lcache_permissions
#endif
    ld ra, 0(sp)
    ld a0, 8(sp)
    ld a1, 16(sp)
    addi sp, sp, 32
    ret
.Lnormal_pointer:
    addi sp, sp, -32
    sd ra, 0(sp)
    sd a0, 8(sp)
    sd a1, 16(sp)
    ld a1, 56(sp)
    bne s5, zero, 1f
    addi a1, a6, 0x300
1:
    li s4, 0
.Lnormal_pointer_control:
    ld t0, 48(sp)
    li t2, 0xaa00000000000000
    or t0, t0, t2
    mv t5, s4
    machine_service 24
    srl s6, s4, s5
    andi s6, s6, 1
    srli t2, s4, 2
    beq t2, zero, 1f
    li s6, 0
1:
    beq s6, zero, .Lnormal_pointer_denied
    ld t1, 0(t0)
    bne t1, a1, .Lfail
    li t3, 0x88776655aa998880
    sd t3, 0(t0)
    ld t1, 0(t0)
    bne t1, t3, .Lfail
#ifdef __riscv_atomic
    amoadd.d t1, zero, (t0)
    bne t1, t3, .Lfail
#endif
#if __riscv_flen
    li t2, FP_VALUE
    FP_TO f1, t2
    FP_STORE f1, 0(t0)
    FP_LOAD f1, 0(t0)
    FP_FROM t1, f1
    bne t1, t2, .Lfail
#endif
#ifdef __riscv_zicbom
    cbo.clean 0(t0)
#endif
#ifdef __riscv_zicboz
    cbo.zero 0(t0)
    mv t4, t0
    li t2, 8
1:
    ld t1, 0(t4)
    bne t1, zero, .Lfail
    addi t4, t4, 8
    addi t2, t2, -1
    bne t2, zero, 1b
#endif
    sd a1, 0(t0)
    pointer_bad_address ((29<<15) | (3<<12) | (6<<7) | 3)
    li t2, 1
    sll t2, t2, s5
    bne s4, t2, 3f
    pointer_protection
3:
    j .Lnormal_pointer_preservation
.Lnormal_pointer_denied:
    pointer_denied_access
.Lnormal_pointer_preservation:
    slli t4, t0, 7
    srli t4, t4, 7
    ld t1, 0(t4)
    bne t1, a1, .Lfail
    addi s4, s4, 1
    sltiu t2, s4, 16
    bne t2, zero, .Lnormal_pointer_control
    li t5, 0
    machine_service 24
#if defined(__riscv_zicbom) || defined(__riscv_zicboz)
    call .Lcache_permissions
#endif
    ld ra, 0(sp)
    ld a0, 8(sp)
    ld a1, 16(sp)
    addi sp, sp, 32
    ret
#if defined(__riscv_zicbom) || defined(__riscv_zicboz)
.Lcache_permissions:
    ld t0, 48(sp)
    li t2, 2
    bne s5, t2, 1f
    andi t2, a6, 1
    slli t2, t2, 12
    la t0, .Lpayload_0
    add t0, t0, t2
    ld t2, 64(sp)
    add t0, t0, t2
    ld a1, 56(sp)
1:
    li t5, -1
    cache_service
#ifdef __riscv_zicbom
    cache_permission 0x0000200f, 0x30
    cache_permission 0x0010200f, 0x40
    cache_permission 0x0020200f, 0x40
#endif
#ifdef __riscv_zicboz
    cache_permission 0x0040200f, 0x80
#endif
    li t5, -2
    cache_service
    ret
#endif
#endif
.Lguest:
    call .Lstate_guest
#ifdef __riscv_zicntr
    li s5, 1
    call .Lcounter_runtime
#endif
    call .Linterrupt_guest
#if __riscv_flen
    call .Lfloating_guest
#endif
#if DITDAH_SSNPM
    li t0, 3
    bne a6, t0, 1f
    li s5, 1
    call .Lnormal_pointer
1:
#endif
    csrr t0, sscratch
    bne t0, a6, .Lfail
    addi t0, t0, 16
    csrw sscratch, t0
    ld t0, 16(sp)
    ld t1, 0(t0)
    ld t2, 24(sp)
    bne t1, t2, .Lfail
    addi t1, a6, 0x300
    sd t1, 0(t0)
    sd a6, 8(sp)
    slli s4, a6, 2
    addi s4, s4, -2
    li s5, 1
    sll s5, s5, s4
    li s6, 0
    mv t5, s5
    li t6, 4
    li s1, 10
    expect_instruction 0x73
    la t0, .Luser
    sub t0, t0, a3
    csrw sepc, t0
    csrw sstatus, zero
#if __riscv_flen
    li t0, 0x2000
    csrw sstatus, t0
#endif
    sub sp, sp, a3
    sret
.Luser:
    wait_interrupt
#ifdef __riscv_zicntr
    li s5, 0
    call .Lcounter_runtime
#endif
    call .Lstate_user
#if DITDAH_SSNPM
    li t0, 3
    bne a6, t0, 1f
    li s5, 0
    call .Lnormal_pointer
1:
#endif
#if __riscv_flen
    FP_FROM t1, f0
    li t2, FP_VALUE
    bne t1, t2, .Lfail
#endif
    ld t0, 8(sp)
    bne t0, a6, .Lfail
    addi t0, t0, 1
    sd t0, 8(sp)
.Luser_ecall:
    ecall
    j .Lfail
.Lguest_trap:
    csrr t0, scause
    blt t0, zero, .Lguest_interrupt
    add sp, sp, a3
    csrr t0, scause
    li t1, 8
    bne t0, t1, .Lfail
    csrr t0, sepc
    la t1, .Luser_ecall
    sub t1, t1, a3
    bne t0, t1, .Lfail
    csrr t0, stval
    bne t0, zero, .Lfail
    ld t0, 8(sp)
    addi t1, a6, 1
    bne t0, t1, .Lfail
    csrr t0, sstatus
    andi t0, t0, 256
    bne t0, zero, .Lfail
    la t0, .Lvirtual_access
    csrw sepc, t0
    li t0, 256
    csrs sstatus, t0
    sret
.Lguest_interrupt:
    li t1, 0x8000000000000000
    addi t2, s4, -1
    or t1, t1, t2
    bne t0, t1, .Lfail
    csrr t0, stval
    bne t0, zero, .Lfail
    csrr t0, sstatus
    andi t1, t0, 2
    bne t1, zero, .Lfail
    andi t0, t0, 256
    bne t0, zero, .Lguest_interrupt_ack
    add sp, sp, a3
.Lguest_interrupt_ack:
#if DITDAH_SSTC
    bne s5, zero, .Lguest_interrupt_injected
    li t0, -1
    csrw 0x14d, t0
.Lguest_interrupt_injected:
#endif
    li t6, 5
    li s1, 10
    expect_instruction 0x73
    addi s6, s6, 1
    csrr t0, sstatus
    andi t0, t0, 256
    bne t0, zero, .Lguest_interrupt_return
    sub sp, sp, a3
.Lguest_interrupt_return:
    sret
.Lvirtual_access:
    .word 0x6c004073 | (5<<15) | (6<<7)
    j .Lfail
.Lguest_exit:
    ecall
    j .Lfail
.Lhost_trap:
    bne s0, zero, .Lexpected_host
    csrr t0, scause
    blt t0, zero, .Lhost_interrupt
    li t2, 2
    beq t0, t2, .Lhost_user_illegal
    li t2, 8
    beq t0, t2, .Lhost_user_return
    csrr t2, sepc
    la t3, .Lexecute_alias_denied
    beq t2, t3, .Lexecute_alias_fault
    li t1, 20
    beq t0, t1, .Limplicit_fault
    beq t0, a0, .Ldata_fault
    csrr t0, 0x600
    andi t0, t0, 0x1c0
    li t1, 0x180
    bne t0, t1, .Lfail
    csrr t0, sscratch
    li t1, 93
    bne t0, t1, .Lfail
    csrr t0, 0x240
    addi t1, a6, 16
    bne t0, t1, .Lfail
    csrr t0, 0x643
    bne t0, zero, .Lfail
    csrr t0, 0x64a
    bne t0, zero, .Lfail
    csrr t0, scause
    li t1, 22
    bne t0, t1, .Lhost_ecall
    csrr t0, sepc
    la t1, .Lvirtual_access
    bne t0, t1, .Lfail
    lw t1, 0(t0)
    csrr t0, stval
    bne t0, t1, .Lfail
    la t0, .Lguest_fault
    csrw sepc, t0
    sret
.Lhost_ecall:
    li t1, 10
    bne t0, t1, .Lfail
    csrr t0, sepc
    la t1, .Lguest_exit
    bne t0, t1, .Lfail
    andi t1, a6, 1
    slli t1, t1, 12
    la t0, .Lpayload_0
    add t0, t0, t1
    ld t2, 32(sp)
    add t0, t0, t2
    ld t0, 0(t0)
    addi t1, a6, 0x300
    bne t0, t1, .Lfail
    ld t0, 40(sp)
    ld t0, 0(t0)
    ld t1, 48(sp)
    bne t0, t1, .Lfail
    addi a6, a6, -1
    bne a6, zero, .Lenter
    addi a2, a2, 1
    li a6, 3
    sltiu t0, a2, 4
    bne t0, zero, .Lenter
    ecall
    j .Lfail
.Lhost_interrupt:
    li t1, 0x8000000000000000
    or t1, t1, s4
    bne t0, t1, .Lfail
    csrr t0, stval
    bne t0, zero, .Lfail
    csrr t0, 0x600
    andi t0, t0, 0x1c0
    li t1, 0x180
#if DITDAH_HPM_COUNTERS
    li t2, 13
    bne s4, t2, .Lhost_interrupt_context
    slli t1, s5, 8
    ori t1, t1, 128
.Lhost_interrupt_context:
#endif
    bne t0, t1, .Lfail
#if DITDAH_HPM_COUNTERS
    li t1, 13
    bne s4, t1, .Lhost_interrupt_injected
    li t0, 0x2000
    csrc sie, t0
    csrc sip, t0
.Lhost_interrupt_injected:
#endif
    csrw 0x645, zero
    addi s6, s6, 1
    sret
.Lguest_fault:
    ld t0, 0(a1)
    j .Lfail
.Ldata_fault:
    csrr t0, 0x600
    andi t0, t0, 0x1c0
    li t1, 0x1c0
    bne t0, t1, .Lfail
    csrr t0, sepc
    la t1, .Lguest_fault
    bne t0, t1, .Lfail
    csrr t0, stval
    bne t0, a1, .Lfail
    li t1, 0
    li t0, 21
    bne a0, t0, .Lfault_value
    srli t1, a1, 2
.Lfault_value:
    csrr t0, 0x643
    bne t0, t1, .Lfail
    csrr t0, 0x64a
    bne t0, zero, .Lfail
    la t0, .Lguest_exit
    csrw sepc, t0
    sret
.Limplicit_fault:
    li t0, 3
    bne a2, t0, .Lfail
    li t0, 2
    bne a6, t0, .Lfail
    csrr t0, 0x600
    andi t0, t0, 0x1c0
    li t1, 0x1c0
    bne t0, t1, .Lfail
    csrr t0, sepc
    la t1, .Lguest
    bne t0, t1, .Lfail
    csrr t0, stval
    bne t0, t1, .Lfail
    csrr t0, 0x643
    li t1, 0x40000004
    bne t0, t1, .Lfail
    csrr t0, 0x64a
    li t1, 0x3000
    bne t0, t1, .Lfail
    call .Lroots
    j .Lretry
.Lhost_user_return:
#if DITDAH_SSNPM
    csrr t3, sepc
    la t2, .Lpointer_user_exit
    bne t3, t2, 1f
    li t0, 256
    csrs sstatus, t0
    la t0, .Lpointer_next
    csrw sepc, t0
    sret
1:
#endif
    ld t2, 24(sp)
    bne t1, t2, .Lfail
    csrr t0, 0x600
    andi t0, t0, 0x3c0
    li t2, 512
    bne t0, t2, .Lfail
    csrr t0, sepc
    la t2, .Lhost_user_ecall
    bne t0, t2, .Lfail
    csrr t0, stval
    bne t0, zero, .Lfail
    csrw 0x600, zero
    la t0, .Lhost_user_denied_setup
    csrw sepc, t0
    sret
.Lhost_user_illegal:
    li t2, 0x55
    bne t1, t2, .Lfail
    csrr t0, 0x600
    andi t0, t0, 0x3c0
    bne t0, zero, .Lfail
    csrr t0, sepc
    la t2, .Lhost_user_denied
    bne t0, t2, .Lfail
    lw t2, 0(t0)
    csrr t0, stval
    bne t0, t2, .Lfail
    li t0, 256
    csrw sstatus, t0
    la t0, .Lguest_memory_done
    csrw sepc, t0
    sret
.Lexecute_alias_fault:
    li t2, 0x55
    bne t1, t2, .Lfail
    li t2, 13
    li t3, 2
    bne a2, t3, .Lexecute_cause
    li t2, 21
.Lexecute_cause:
    bne t0, t2, .Lfail
    csrr t0, stval
    bne t0, t4, .Lfail
    csrr t0, 0x600
    andi t0, t0, 0x1c0
    li t2, 64
    bne t0, t2, .Lfail
    csrr t0, 0x643
    li t2, 2
    bne a2, t2, .Lexecute_vs_fault
    srli t2, t4, 2
    bne t0, t2, .Lfail
    j .Lexecute_fault_info
.Lexecute_vs_fault:
    bne t0, zero, .Lfail
.Lexecute_fault_info:
    csrr t0, 0x64a
    bne t0, zero, .Lfail
    la t0, .Lguest_restore
    csrw sepc, t0
    sret
.Lfail:
    li a5, 1
    li s0, 0
    ebreak
    j .Lfail
.Lmachine_trap:
    bne s0, zero, .Lexpected_machine
    csrr sp, mscratch
    csrr t0, mcause
    li t1, 9
    beq t0, t1, .Lmachine_return
    li a5, 1
.Lmachine_return:
    la t0, .Lfinish
    csrw mepc, t0
    li t0, 0x1800
    csrw mstatus, t0
    mret
.Lexpected_machine:
    csrr t3, mcause
    li t4, 9
    bne t3, t4, .Lfail
    bne t3, s1, .Lfail
    csrr t3, mepc
    bne t3, s0, .Lfail
    csrr t4, mtval
    bne t4, zero, .Lfail
    li t4, 17
    bne t6, t4, .Lexpected_machine_state
    li t4, 0x200000
    csrc mstatus, t4
    csrs mstatus, t5
    j .Lexpected_machine_return
.Lexpected_machine_state:
#if DITDAH_SSNPM
    li t4, 23
    beq t6, t4, .Lpointer_machine
    li t4, 24
    beq t6, t4, .Lnormal_pointer_machine
    li t4, 25
    beq t6, t4, .Lpointer_protection_machine
    li t4, 26
    beq t6, t4, .Lpointer_protection_restore
#if defined(__riscv_zicbom) || defined(__riscv_zicboz)
    li t4, 27
    beq t6, t4, .Lcache_permission_machine
#endif
#endif
#ifdef __riscv_zicntr
    li t4, 16
    bltu t6, t4, .Lexpected_machine_state_enable
    li t4, 23
    bltu t6, t4, .Lcounter_machine
.Lexpected_machine_state_enable:
#endif
.irp n,0,1,2,3
    csrw (0x30c+\n), t5
    csrw (0x60c+\n), zero
    csrw (0x60c+\n), t6
.endr
.Lexpected_machine_return:
    csrr t3, mepc
    addi t3, t3, 4
    csrw mepc, t3
    li s0, 0
    mret
#if DITDAH_SSNPM
.Lpointer_machine:
    blt t5, zero, .Lpointer_warl
    srli t3, t5, 1
    andi t3, t3, 1
    slli t4, t3, 33
    csrw 0x10a, t4
    xori t3, t3, 1
    slli t3, t3, 49
    andi t4, t5, 1
    slli t4, t4, 8
    ori t4, t4, 512
    or t3, t3, t4
    csrw 0x600, t3
    srli t3, t5, 2
    andi t3, t3, 1
    slli t3, t3, 33
    csrw 0x60a, t3
    li t4, 0x80000
    csrc mstatus, t4
    srli t3, t5, 3
    andi t3, t3, 1
    slli t3, t3, 19
    csrs mstatus, t3
    srli t3, t5, 4
    andi t3, t3, 1
    slli t3, t3, 19
    li t4, 0x40000
    or t3, t3, t4
    csrw 0x200, t3
    j .Lexpected_machine_return
.Lpointer_warl:
    li t5, 0
1:
    slli t3, t5, 32
    csrw 0x10a, t3
    csrw 0x60a, t3
    slli t3, t5, 48
    csrw 0x600, t3
    pointer_warl_read 0x10a, 32
    pointer_warl_read 0x60a, 32
    pointer_warl_read 0x600, 48
    addi t5, t5, 1
    sltiu t3, t5, 4
    bne t3, zero, 1b
    csrw 0x10a, zero
    csrw 0x60a, zero
    csrw 0x600, zero
    li t3, 0x80000
    csrc mstatus, t3
    li t3, 0x40000
    csrw 0x200, t3
    j .Lexpected_machine_return
.Lnormal_pointer_machine:
    andi t3, t5, 1
    slli t3, t3, 33
#if defined(__riscv_zicbom) || defined(__riscv_zicboz)
    ori t3, t3, 0xf0
    li t4, 0xf0
    csrs 0x30a, t4
#endif
    csrw 0x10a, t3
    srli t3, t5, 1
    andi t3, t3, 1
    slli t3, t3, 33
#if defined(__riscv_zicbom) || defined(__riscv_zicboz)
    ori t3, t3, 0xf0
#endif
    csrw 0x60a, t3
    li t4, 0x80000
    csrc mstatus, t4
    srli t3, t5, 2
    andi t3, t3, 1
    slli t3, t3, 19
#if __riscv_flen
    li t4, 0x2000
    or t3, t3, t4
#endif
    csrs mstatus, t3
    srli t3, t5, 3
    andi t3, t3, 1
    slli t3, t3, 19
#if __riscv_flen
    li t4, 0x42000
#else
    li t4, 0x40000
#endif
    or t3, t3, t4
    csrw 0x200, t3
    srl t3, t5, s5
    andi t3, t3, 1
    beq t3, zero, .Lexpected_machine_return
    srli t3, t5, 2
    bne t3, zero, .Lexpected_machine_return
    csrr t3, mstatus
    li t4, 0x8000021800
    csrc mstatus, t4
    slli t4, s5, 11
    li t2, 0x8000020000
    or t4, t4, t2
    csrs mstatus, t4
    ld t1, 0(t0)
    csrw mstatus, t3
    bne t1, a1, .Lfail
    li t4, 0x8000021800
    csrc mstatus, t4
    xori t4, s5, 1
    slli t4, t4, 11
    or t4, t4, t2
    csrs mstatus, t4
    .word 0x6c004073 | (5<<15) | (6<<7)
    csrw mstatus, t3
    bne t1, a1, .Lfail
    j .Lexpected_machine_return
.Lpointer_protection_machine:
    andi t3, a6, 1
    slli t3, t3, 12
    la t4, .Lpayload_0
    add t3, t3, t4
    csrr t4, mhartid
#ifdef __riscv_zicboz
    slli t4, t4, 6
#else
    slli t4, t4, 3
#endif
    add t3, t3, t4
    srli t3, t3, 6
    slli t3, t3, 4
    ori t3, t3, 7
    csrw pmpaddr0, t3
    li t4, -1
    csrw pmpaddr1, t4
    li t4, 0x1f18
    csrw pmpcfg0, t4
    j .Lexpected_machine_return
.Lpointer_protection_restore:
    li t4, -1
    csrw pmpaddr0, t4
    li t4, 31
    csrw pmpcfg0, t4
    j .Lexpected_machine_return
#if defined(__riscv_zicbom) || defined(__riscv_zicboz)
.Lcache_permission_machine:
    blt t5, zero, .Lcache_permission_saved
    li t3, 0xf0
    xor t3, t3, a0
    cache_environment 0x30a, 0
    cache_environment 0x60a, 1
    cache_environment 0x10a, 2
    j .Lexpected_machine_return
.Lcache_permission_saved:
    li t4, -1
    beq t5, t4, .Lcache_permission_capture
    cache_environment 0x30a, 0, 1
    cache_environment 0x60a, 4, 1
    cache_environment 0x10a, 8, 1
    j .Lexpected_machine_return
.Lcache_permission_capture:
    csrr t3, 0x30a
    andi s6, t3, 0xf0
    csrr t3, 0x60a
    andi t3, t3, 0xf0
    slli t3, t3, 4
    or s6, s6, t3
    csrr t3, 0x10a
    andi t3, t3, 0xf0
    slli t3, t3, 8
    or s6, s6, t3
    j .Lexpected_machine_return
#endif
#endif
#ifdef __riscv_zicntr
.Lcounter_machine:
    li t4, 16
    bne t6, t4, .Lcounter_machine_event
    li t3, -1
    csrw 0x320, t3
    li t3, 0x1122
    csrw 0xb00, t3
    li t3, 0x3344
    csrw 0xb02, t3
    li t3, 0x5566
    csrw 0xb03, t3
    li t3, 0x8000000000000000
    csrw 0x323, t3
.Lcounter_machine_masks:
    andi t3, t5, 1
    neg t3, t3
    csrw 0x306, t3
    srli t3, t5, 1
    andi t3, t3, 1
    neg t3, t3
    csrw 0x606, t3
    srli t3, t5, 2
    andi t3, t3, 1
    neg t3, t3
    csrw 0x106, t3
    j .Lexpected_machine_return
.Lcounter_machine_event:
#if DITDAH_HPM_COUNTERS
    li t4, 19
    bne t6, t4, .Lcounter_machine_overflow
    csrw 0x323, t5
    csrw 0xb03, zero
    li t3, 5
    csrw 0x320, t3
    li t5, 7
    j .Lcounter_machine_masks
.Lcounter_machine_overflow:
    li t4, 22
    bne t6, t4, .Lcounter_machine_timer
    li t3, 0x7000000000000001
    csrw 0x323, t3
    li t3, -1
    csrw 0xb03, t3
    li t3, 0x2000
    csrc mip, t3
    csrs mideleg, t3
    csrs mie, t3
    li t3, 5
    csrw 0x320, t3
    li t5, 7
    j .Lcounter_machine_masks
#endif
.Lcounter_machine_timer:
#if DITDAH_SSTC
    li t4, 18
    bne t6, t4, .Lcounter_machine_timer_check
    andi t3, t5, 1
    slli t3, t3, 63
    csrw 0x30a, t3
    srli t3, t5, 2
    andi t3, t3, 1
    slli t3, t3, 63
    csrw 0x60a, t3
    csrr t3, time
    neg t3, t3
    csrw 0x605, t3
    csrw 0x24d, zero
    csrw 0x604, zero
    csrw 0x645, zero
    li t3, 0x444
    csrw 0x603, t3
    srli t3, t5, 1
    andi t3, t3, 1
    neg t3, t3
    csrw 0x306, t3
    srli t3, t5, 3
    andi t3, t3, 1
    neg t3, t3
    csrw 0x606, t3
    li t3, -1
    csrw 0x106, t3
    j .Lexpected_machine_return
.Lcounter_machine_timer_check:
    li t4, 20
    bne t6, t4, .Lcounter_machine_timer_arm
    csrr t3, 0x24d
    bne t3, t5, .Lfail
    li t4, 0
    bne t5, zero, .Lcounter_machine_timer_pending
    andi t3, s4, 5
    li t4, 5
    xor t4, t3, t4
    seqz t4, t4
    slli t4, t4, 6
.Lcounter_machine_timer_pending:
    csrr t3, 0x644
    bne t3, t4, .Lfail
    li t3, -1
    csrw 0x24d, t3
    j .Lexpected_machine_return
.Lcounter_machine_timer_arm:
    li t4, 21
    bne t6, t4, .Lfail
    csrr t3, time
    csrr t4, 0x605
    add t3, t3, t4
    addi t3, t3, 128
    csrw 0x24d, t3
    li t3, 64
    csrw 0x603, t3
    csrw 0x604, t3
    j .Lexpected_machine_return
#else
    j .Lfail
#endif
#endif
.Lexpected_host:
    csrr t3, scause
    bne t3, s1, .Lfail
    csrr t3, sepc
    bne t3, s0, .Lfail
#if DITDAH_SSNPM
.irp cause,5,7,13,15,21,23
    li t4, \cause
    beq s1, t4, .Lpointer_fault
.endr
#endif
    csrr t4, 0x600
    andi t3, t4, 64
    bne t3, zero, .Lfail
    csrr t3, stval
    li t2, 0x55
    bne t1, t2, .Lfail
    li t2, 10
    beq s1, t2, .Lexpected_control
    andi t4, t4, 0x180
    mv t2, s0
    li t3, 0x80
    bne t4, t3, .Lexpected_encoding
    add t2, t2, a3
.Lexpected_encoding:
    lwu t2, 0(t2)
    csrr t3, stval
    bne t3, t2, .Lfail
    li t3, 0x22000073
    beq t2, t3, .Lexpected_machine_service
    j .Lexpected_return
#if DITDAH_SSNPM
.Lpointer_fault:
    li t2, 0x55
    bne t1, t2, .Lfail
    csrr t3, 0x600
    andi t3, t3, 64
    li t4, 64
    bne t3, t4, .Lfail
    csrr t3, stval
    bne t3, t0, .Lfail
    csrr t3, 0x64a
    bne t3, zero, .Lfail
    li t4, 0
    li t3, 21
    beq s1, t3, 1f
    li t3, 23
    bne s1, t3, 2f
1:
    srli t4, t0, 2
2:
    csrr t3, 0x643
    bne t3, t4, .Lfail
    j .Lexpected_return
#endif
.Lexpected_machine_service:
    csrr t3, 0x600
    andi t3, t3, 256
    bne t3, zero, .Lexpected_machine_frame
    add sp, sp, a3
.Lexpected_machine_frame:
    addi sp, sp, -16
    sd s0, 0(sp)
    sd s1, 8(sp)
    li s1, 9
    expect_instruction 0x73
    ld s0, 0(sp)
    ld s1, 8(sp)
    addi sp, sp, 16
    csrr t3, 0x600
    andi t3, t3, 256
    bne t3, zero, .Lexpected_return
    sub sp, sp, a3
    j .Lexpected_return
.Lexpected_control:
    bne t3, zero, .Lfail
    li t2, 1
    bne t6, t2, .Lexpected_dirty
    csrr t3, sstatus
    li t4, -24577
    and t3, t3, t4
    or t3, t3, t5
    csrw sstatus, t3
    j .Lexpected_return
.Lexpected_dirty:
    li t2, 2
    bne t6, t2, .Lexpected_event
    csrr t3, sstatus
    srli t4, t3, 63
    beq t4, zero, .Lfail
    srli t3, t3, 13
    andi t3, t3, 3
    li t4, 3
    bne t3, t4, .Lfail
    j .Lexpected_return
.Lexpected_event:
    li t2, 6
    bne t6, t2, .Lexpected_injection
    li t3, 0x200000
    csrc 0x600, t3
    csrs 0x600, t5
    j .Lexpected_return
.Lexpected_injection:
    csrw 0x604, zero
    csrw 0x645, zero
    li t2, 5
    beq t6, t2, .Lexpected_return
    li t3, 0
    li t2, 3
    beq t6, t2, .Lexpected_delegation
    li t2, 4
    bne t6, t2, .Lfail
    li t3, 0x444
.Lexpected_delegation:
    csrw 0x603, t3
    csrw 0x645, t5
    csrw 0x604, t5
    csrr t3, 0x644
    bne t3, t5, .Lfail
    csrr t3, sip
    li t4, 0x444
    and t3, t3, t4
    bne t3, zero, .Lfail
.Lexpected_return:
    csrr t3, sepc
    addi t3, t3, 4
    csrw sepc, t3
    li s0, 0
    sret
.Lfinish:
    csrw 0x280, zero
    csrw 0x680, zero
    csrw pmpcfg0, zero
    csrw medeleg, zero
    csrw 0x602, zero
    csrw mtvec, a7
    csrw mstatus, a4
    ld t0, 56(sp)
    csrw mscratch, t0
    la a0, .Lprefix
    call console_put_words
    csrr a0, mhartid
    sltiu t0, a0, 10
    li t1, 87
    beq t0, zero, .Ldigit
    li t1, 48
.Ldigit:
    add a0, a0, t1
    call console_putc
    la a0, .Lsuffix
    call console_put_words
    mv a0, a5
    ld ra, 0(sp)
    ld s0, 64(sp)
    ld s1, 72(sp)
    ld s2, 80(sp)
    ld s3, 88(sp)
    ld s4, 96(sp)
    ld s5, 104(sp)
    ld s6, 112(sp)
    addi sp, sp, 128
    ret
.section .rodata,"a",@progbits
.balign 4
.Lprefix:
    .word 104, 97, 114, 116, 32, 0
.Lsuffix:
    .word 32, 111, 110, 108, 105, 110, 101, 10, 0
.section .data,"aw",@progbits
.balign 16384
.Lg_root0:
    .zero 16384
.Lg_root1:
    .zero 16384
.Lvs_root0:
    .zero 4096
.Lvs_root1:
    .zero 4096
.Lvs_root2:
    .zero 4096
.Ldata_l1_0:
    .zero 4096
.Ldata_l0_0:
    .zero 4096
.Ldata_l1_1:
    .zero 4096
.Ldata_l0_1:
    .zero 4096
.Lpayload_0:
    .zero 4096
.Lpayload_1:
    .zero 4096
