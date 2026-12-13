# Verification

<!-- SPDX-FileCopyrightText: 2026 Huang Rui <vowstar@gmail.com> -->
<!-- SPDX-License-Identifier: MIT -->

Run commands from the repository root inside `nix develop`.
The shell provides RTL generation, Verilator, Icarus Verilog, formal tools, Python test dependencies and RISC-V GDB.
It does not provide every software or external-debug dependency below.

## Dependencies

| Consumer | Additional requirements |
| --- | --- |
| Freestanding software | RISC-V GCC/binutils; `RISCV_PREFIX` defaults to `riscv64-unknown-elf-` |
| External debug and full signoff | OpenOCD and RISC-V GDB; Makefile variables `OPENOCD` and `RISCV_GDB` select executables |
| Debug probe compilation | `riscv64-unknown-elf-gcc` is also required explicitly; this probe does not use `RISCV_PREFIX` |
| RTOS software | `ZEPHYR_BASE` checkout and its build dependencies, including CMake and Ninja |
| External architectural tests | `ARCH_TEST_DIR` checkout and the Python/tool dependencies used by [the builder](../scripts/build_arch_tests.py) |
| Vector differential tests | `spike` and `sail_riscv_sim` with RVV 1.0 (`VLEN=128..2048`) and RISC-V GCC supporting `V`, `Zvfhmin`, `Zvbb` and `Zvkt` |

The RTOS builder requires revision `dccb09599635bdff17633fa7e9dab014b91dce90` and rejects tracked changes.
See [the RTOS builder](../scripts/build_zephyr.py) for its toolchain and SDK requirements.
The architectural-test builder requires ACT 0.3.0, Sail 0.13.1, pyjson5 and ruamel.yaml, with its pinned clean source checkout.
External software and model runs record their actual versions and inputs; unavailable tools do not count as passing evidence.

## Test selection

| Command | Scope | Output |
| --- | --- | --- |
| `make config` | Generate the default configuration | `result/ditdah_a1_config.json` |
| `make check` | Parameter, region and serialization contracts | Command status and diagnostics |
| `make verify-simulation` | Scalar and multicore RTL simulation | `result/verify`, `result/multicore` |
| `make verify-software` | Freestanding console and integer programs | `result/software` |
| `make verify-supervisor-memory` | Page attributes, maintenance, pointer masking and 1/2/16-hart software | `result/supervisor-memory` |
| `make verify-hypervisor` | Guest software/console on 1/2/16 harts, unit contracts and module-level formal checks | `result/hypervisor` |
| `make verify-jtag` | JTAG transport and DMI crossing simulation/formal | `result/jtag-signoff` |
| `make verify-signoff` | Complete hardware campaign, including external debug and platform software | `result/` |
| `make verify-width-software` | Same loaded software across 1–3 issue and 1/2/16 harts | `result/software/widths` |
| `make verify-zephyr-long` | Long RTOS workloads on 1/2/16 harts | `result/software` |
| `make verify-vector-diff` | Commit-trace RVV 1.0 differential checks against Spike and Sail plus negative controls | `result/vector-diff` |
| `make verify-vector-formal` | Zvkt 165-opcode timing miter, VRF, CSR and vector LSU formal proofs plus mutations | `result/vector-formal` |
| `make verify-vector-smp` | 1/2/16-hart writeback-cache Sv39 SMP vector C software and coherence negative control | `result/vector-smp` |
| `make verify-vector-matrix` | 128/64..2048/512 VLEN/DLEN three-way differential checks and 2048/2048 lint | `result/vector-matrix` |
| `make verify-sv48` | Sv48 and Sv48x4 mode combinations, high addresses, leaf permissions, ASID transitions, CSR and walker proofs at both widths, and the RVA23 system gate | `result/sv48`, `result/vector-rva23` |
| `make verify-vector-rva23` | Single unified RVA23S64 configuration across V, Zicclsm, H, Sv48x4, CBO, Sstc and 2-hart SMP | `result/vector-rva23` |
| `make verify-vector-all` | Full vector ISA, system/H-ext, formal, SMP and VLEN/DLEN matrix campaign | `result/vector-all` |

Targeted standalone Python runners exercise individual subsystems with formal proofs, logic-depth gates and negative controls:

| Runner | Scope |
| --- | --- |
| `test/lsu_dcache_perf.py` | STLF store buffer, 1–4 MSHR L1D, 4-core RVWMO/LR-SC litmus, SBY proofs and logic depth |
| `test/rvc_wide_fetch.py` | RVC wide fetch parcel alignment, FBTB/TAGE/RAS uplift and formal checks |
| `test/fp16_bf16_zbc_verify.py` | Scalar/vector Zbc, Zfh, Zfbfmin, Zvfh, Zvfbfmin, Zvfbfwma and Zvkt timing checks |
| `test/hpm_mmu_pmp_verify.py` | 32-entry PMP, 32-entry L2 STLB, 9-bit ASID, persistent VTLB, 17 HPM events and depth |
| `test/ras_power_verify.py` | SECDED ECC, RERI 1.0, Smrnmi, Q-Channel power, HartResetFence, formal proofs and mutations |
| `test/prefetch_dma_verify.py` | L2 stride prefetcher bandwidth, multi-outstanding coherent DMA, OOO AXI writes, SBY and depth |
| `test/debug_triggers_verify.py` | Sdtrig triggers, Debug 1.0 SBA, hardware trace ingress and formal checks |
| `test/platform_sim.py`, `test/irq_dma_torture.py` | PLIC/ACLINT SSWI/CDC platform bring-up and 4H/8H concurrent IRQ + coherent DMA torture |
| `test/syntheke_fpga_uart_verify.py` | Syntheke protocol negotiation, FPGA memory replacement, Verilator lint, and UART/PLIC E2E |

Full campaigns and software matrices are separate from the initial RTL build and can take hours.
Pass `--formal-layers` to `build-ditdah-a1` to generate separated SystemVerilog formal bind files (`formal/`) without polluting simulation RTL.
Use [Makefile](../Makefile) for component gates, output overrides and prerequisites.
`FORMAL_JOBS` controls independent proof partitions; `SOFTWARE_JOBS` controls software schedules.
These settings do not automatically parallelize one simulated processor.

## Coverage and acceptance

Simulation checks standalone Core and AXI integration with the instruction model, independent memory checks and parameter contracts.
ISA and software checks cover selected integer/FP operations, compressed fetch, counters, interrupts, memory maintenance and translation.
Multicore checks retain per-hart instruction state and memory ordering from actual bus service.
Software acceptance requires target-generated console bytes and per-hart result publication, with interrupt/atomic witnesses where required.

Formal properties check authorization, ownership, cancellation, retirement and error routing under their declared abstractions and assumptions.
Cache control proofs abstract array values; native-array and content tests check storage behavior separately.
Arithmetic simulation and selected RVFI instruction models supplement control proofs.
Unbounded safety, bounded checks, reachability and mutation rejection are distinct results.

Read each runner's summaries, configuration manifests and raw logs together.
A successful build alone does not establish execution or checker acceptance.
Reports apply to their recorded source, configuration, software and executed cases.
Failures, timeouts, SKIP and unavailable tests are separate from successful checks.

These campaigns do not establish complete ISA/Profile compliance or physical signoff.
RTL console/SMP results do not establish Linux startup or FPGA operation.
