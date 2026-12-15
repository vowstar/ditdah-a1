# DitDah-A1 Commercial Positioning and Design Objectives

<!-- SPDX-FileCopyrightText: 2026 Huang Rui <vowstar@gmail.com> -->
<!-- SPDX-License-Identifier: MIT -->

## Target Role

DitDah-A1 is a high-efficiency, 2- to 3-wide in-order superscalar RV64GC/RVA23 application and vector cluster core designed for:

- Multi-core Linux and KVM efficiency clusters (1 to 16 coherent harts over AMBA 5 CHI Issue E or cluster ring).
- Many-core edge compute and RVV 1.0 vector co-processing where performance per mm2 and performance per mW dominate.
- SmartNIC, DPU, automotive, and robotics control-plane and vector workloads requiring standard RISC-V ISA compliance.

## Architectural Priorities

1. **Performance density and energy efficiency**: preserve compact core area (~0.05 mm2 per cached scalar core on advanced nodes) and high CoreMark/mW.
2. **Zero CoreMark/MHz regression**: protect the 2-cycle load-to-use and 0-cycle simple-ALU bypass contract (`>= 5.80` CoreMark/MHz on cached 3-wide configurations) during every timing improvement.
3. **Balanced frequency sweet spot**: eliminate deep serial control, arbitration, PMP, decode, bypass, and FMA cones to reach high-frequency operating points cleanly without inflating leakage or verification complexity.
4. **Memory-system and vector throughput**: use native single-port-compatible L1/L2/directory cache contracts, byte-masked writeback store buffers, non-blocking MSHRs, CHI-E DCT/DMT, and sustained RVV 1.0 memory bandwidth.
5. **Dual operating profiles from one RTL**: support both a low-leakage efficiency profile and a high-frequency profile through standard synthesis library and memory-macro selection rather than diverging RTL architectures.

## Explicit Non-Goals

- Do not trade away 2-cycle load-to-use (such as splitting L1D hits to 3 cycles) or add fragile speculative way predictors solely to chase extreme worst-case-corner clock targets.
- Do not convert this in-order core into an over-pipelined (12+ stage), high-leakage design; peak single-thread frequencies above the in-order sweet spot belong in a separate out-of-order core family.
- Do not introduce non-standard or vendor-specific ISA extensions.
