# Verification

<!-- SPDX-FileCopyrightText: 2026 Huang Rui <vowstar@gmail.com> -->
<!-- SPDX-License-Identifier: MIT -->

Run commands from the repository root inside `nix develop`, which provides RTL generation, Verilator, Icarus Verilog, formal tools, Python test dependencies and RISC-V GDB.
Additional tools are needed for software, external-debug and model-differential targets below.

## Dependencies

| Consumer | Additional requirements |
| --- | --- |
| Freestanding software | RISC-V GCC/binutils; `RISCV_PREFIX` defaults to `riscv64-unknown-elf-` |
| External debug and full signoff | OpenOCD and RISC-V GDB (`OPENOCD`, `RISCV_GDB`) |
| Debug probe compilation | `riscv64-unknown-elf-gcc` explicitly (does not use `RISCV_PREFIX`) |
| RTOS software | `ZEPHYR_BASE` checkout at `dccb09599635bdff17633fa7e9dab014b91dce90` (clean tree) plus CMake/Ninja; see [build_zephyr.py](../scripts/build_zephyr.py) |
| External architectural tests | Pinned clean `ARCH_TEST_DIR` checkout (ACT 0.3.0, Sail 0.13.1, pyjson5, ruamel.yaml); see [build_arch_tests.py](../scripts/build_arch_tests.py) |
| Vector differential tests | `spike` and `sail_riscv_sim` with RVV 1.0 (`VLEN=128..2048`) and RISC-V GCC supporting `V`, `Zvfhmin`, `Zvbb`, `Zvkt` |

External software and model runs record their actual versions and inputs; unavailable tools do not count as passing evidence.

## Test selection

| Command | Scope | Output |
| --- | --- | --- |
| `make config` | Generate the default configuration | `result/ditdah_a1_config.json` |
| `make check` | Parameter, region and serialization contracts | Command status and diagnostics |
| `make verify-simulation` | Scalar and multicore RTL simulation | `result/verify`, `result/multicore` |
| `make verify-interconnect` | Coherent interconnect, single-cluster L2 and 2×2 cluster-ring suites | `result/interconnect` |
| `make verify-software` | Freestanding console and integer programs | `result/software` |
| `make verify-supervisor-memory` | Page attributes, maintenance, pointer masking and 1/2/16-hart software | `result/supervisor-memory` |
| `make verify-hypervisor` | Guest software/console on 1/2/16 harts, unit contracts and module formal checks | `result/hypervisor` |
| `make verify-jtag` | JTAG transport and DMI crossing simulation/formal | `result/jtag-signoff` |
| `make verify-signoff` | Complete 24-gate hardware campaign, including external debug and platform software | `result/signoff` |
| `make verify-width-software` | Same loaded software across 1–3 issue and 1/2/16 harts | `result/software/widths` |
| `make verify-zephyr-long` | Long RTOS workloads on 1/2/16 harts | `result/software` |
| `make verify-vector-diff` | Commit-trace RVV 1.0 differential checks against Spike/Sail plus negative controls | `result/vector-diff` |
| `make verify-vector-formal` | Zvkt 165-opcode timing miter, VRF, CSR and vector LSU formal proofs plus mutations | `result/vector-formal` |
| `make verify-vector-smp` | 1/2/16-hart writeback-cache Sv39 SMP vector C software and coherence negative control | `result/vector-smp` |
| `make verify-vector-matrix` | 128/64..2048/512 VLEN/DLEN three-way differential checks and 2048/2048 lint | `result/vector-matrix` |
| `make verify-sv48` | Sv48/Sv48x4 modes, high addresses, permissions, ASID, CSR/walker proofs and RVA23 gate | `result/sv48`, `result/vector-rva23` |
| `make verify-vector-rva23` | Unified RVA23S64 configuration across V, Zicclsm, H, Sv48x4, CBO, Sstc and 2-hart SMP | `result/vector-rva23` |
| `make verify-vector-all` | Full vector ISA, system/H-ext, formal, SMP and VLEN/DLEN matrix campaign | `result/vector-all` |

Standalone Python runners exercise individual subsystems with formal proofs, logic-depth gates and negative controls:

| Runner | Scope |
| --- | --- |
| `test/lsu_dcache_perf.py` | STLF store buffer, 1–4 MSHR L1D, 4-core RVWMO/LR-SC litmus, SBY proofs and logic depth |
| `test/rvc_wide_fetch.py` | RVC wide fetch parcel alignment, FBTB/TAGE/RAS uplift and formal checks |
| `test/fp16_bf16_zbc_verify.py` | Scalar/vector Zbc, Zfh, Zfbfmin, Zvfh, Zvfbfmin, Zvfbfwma and Zvkt timing checks |
| `test/hpm_mmu_pmp_verify.py` | 32-entry PMP, 32-entry L2 STLB, 9-bit ASID, persistent VTLB, 17 HPM events and depth |
| `test/ras_power_verify.py` | SECDED ECC, RERI 1.0, Smrnmi, Q-Channel power, HartResetFence, formal proofs and mutations |
| `test/prefetch_dma_verify.py` | L2 stride prefetcher bandwidth, multi-outstanding coherent DMA, OOO AXI writes, SBY and depth |
| `test/debug_triggers_verify.py` | Sdtrig triggers, Debug 1.0 SBA, hardware trace ingress and formal checks |
| `test/platform_sim.py`, `test/irq_dma_torture.py` | PLIC/ACLINT SSWI/CDC platform bring-up and 4/8-hart concurrent IRQ + coherent DMA torture |
| `test/syntheke_fpga_uart_verify.py` | Syntheke protocol negotiation, FPGA memory replacement, Verilator lint and UART/PLIC E2E |
| `test/fpu_diff.py` | Cycle-by-cycle scalar and vector IEEE 754 differential checks and negative controls |
| `test/test_release.py` | Unit tests for the seven release profiles, zero-leak archive audits and publication checks |
| `test/test_chi_e_*.py` | AMBA 5 CHI Issue E link, RN-F, HN-F/ICN (DCT/DMT), RN-I/SN-F, external CHI-E/AXI5 L1 and system suites |

Full campaigns and software matrices are separate from the initial RTL build and can take hours.
Pass `--formal-layers` to `build-ditdah-a1` for separated SystemVerilog formal bind files (`formal/`).
Use [Makefile](../Makefile) for component gates, output overrides and prerequisites; `FORMAL_JOBS` and `SOFTWARE_JOBS` parallelize independent partitions, not a single simulated processor.

## Coverage and acceptance

Simulation checks standalone Core and AXI integration against the instruction model, independent memory checks and parameter contracts across integer/FP, compressed fetch, counters, interrupts, maintenance, translation and multicore bus ordering.
Software acceptance requires target-generated console bytes and per-hart result publication, with interrupt or atomic witnesses where required.
Formal properties check authorization, ownership, cancellation, retirement and error routing under declared abstractions (cache control proofs abstract array contents; native-array, content, arithmetic and selected RVFI checks run separately).
Unbounded safety, bounded checks, reachability and mutation rejection are distinct results.

Read each runner's summaries, configuration manifests and raw logs together: a successful build alone does not establish checker acceptance, reports apply only to their recorded inputs and executed cases, and failures, timeouts, SKIP or unavailable tests are distinct from passes.
These campaigns do not establish official ISA/Profile certification, physical signoff, Linux startup or FPGA board operation.
