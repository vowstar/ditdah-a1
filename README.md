# DitDah-A1

DitDah-A1 is a configurable 64-bit RISC-V processor with up to sixteen coherent harts.
It uses an eight-stage, in-order pipeline with one to three issue lanes.

## Architecture

![DitDah-A1 64-bit RISC-V superscalar core and coherent multi-hart SoC architecture](doc/ditdah_a1_microarchitecture.drawio.svg)

## Features

| Component | Current implementation |
| --- | --- |
| ISA | RV64I/Zicsr/Zifencei with optional M/A/C/F/D, Zba/b/c/s, Zfh/min, Zfbfmin, Zfa, Zicond/Zimop/Zcb/Zcmop, Zawrs, Zicbo*, and RVV 1.0 (V, Zvfh/min, Zvfbfmin/wma, Zvbb, Zvkt) |
| Execution | 1–3 issue in-order scalar core (FBTB/TAGE/RAS, RVC wide fetch, 0/4/8-entry STLF store buffer); optional chained RVV 1.0 (VLEN 128–2048, DLEN 64–2048, ELEN=64) |
| Privilege | M, optional M/U, M/S/U, H (HS/VS/VU), Smrnmi, Sstc, Sscofpmf (17 HPM events); Bare, Sv39/Sv48, Svade, Sv39x4/Sv48x4 with I/D TLB and L2 STLB |
| Protection | 0, 16, or 32 PMP entries per hart (including internal memory and device paths); optional SECDED cache ECC, RERI 1.0, and per-hart reset fence |
| Memory | Private L1I/L1D (MOESI WB/WA, 1–4 MSHRs), 4-bank L2 (optional stride prefetcher), and optional coherent cluster interconnect: standard AMBA 5 CHI Issue E (L-Credit pipelining, DCT, DMT) assembled via Syntheke, or ClusterCrossbar/ClusterRing + HomeNode/L3 |
| Interfaces | 1–4× Memory AXI4 (64–512b) or optional AXI5 L1 (`AWATOP`/`AWAKEUP`/poison), optional external CHI-E port, split MMIO AXI4, Coherent DMA AXI4, ACLINT/PLIC 1.0, JTAG Debug 1.0, Q-Channel power |

The default uses one single-issue, M-mode hart with M/A, Bare addressing, and no caches, PMP, interrupts, vector unit or JTAG.
Optional Svnapot, Svpbmt, Svinval and host/guest pointer masking extend supervisor memory; atomic accesses require a qualified region with end-to-end exclusive monitoring.
Mandatory RVA23S64 ISA extensions are verified in a single unified configuration (Sv39 and Sv48 implemented; Sv57 is not implemented).

See the [system top](ditdah_a1/src/DitDahA1.scala), [core](ditdah_a1/src/DitDahA1Core.scala), [parameters](ditdah_a1/src/DitDahA1Parameter.scala) and [commercial objectives](doc/commercial_objectives.md).

## Build

Use Nix with flakes enabled from the repository root:

```bash
nix develop
make config
make check
configure-ditdah-a1 --rtl --config result/ditdah_a1_config.json --output result/checked.json
build-ditdah-a1 --config result/checked.json --output result/rtl
```

`result/rtl` contains SystemVerilog, `filelist.f` and `ditdah_a1_config.json`.
Pass `--formal-layers` for separated SystemVerilog formal bind files under `result/rtl/formal/`, and `--no-trace` to omit trace binds.
Replace behavioral `StorageArray` modules via [replace_memories_fpga.py](scripts/replace_memories_fpga.py) before FPGA synthesis (or with target SRAM wrappers for ASIC flows).
`make rtl` independently generates the default configuration without reading `make config` output.
Pre-packaged SystemVerilog release profiles and publication workflow are documented in [Release RTL](doc/release.md).

## Configuration and integration

Edit the generated configuration's `parameters` object and pass it via `--config`.
Without `--rtl`, `configure-ditdah-a1` checks the parameter schema (including unimplemented targets), while `build-ditdah-a1` validates the selected top.
See [Configuration](doc/configuration.md) for supported values, memory requirements, fault behavior and integration contracts.
System JTAG requires explicit `jtagIdcode` and `debugBase`, with attached AXI peers following `systemResetActive`; standalone Core/Backend builds with `enableJtag` expose a debug execution port instead of JTAG pins.

## Verification

```bash
make verify-simulation  # scalar and multicore RTL checks
make verify-signoff     # full hardware verification campaign
```

The campaign covers software, protocol checks, separated formal-layer SVA properties, logic-depth gates and negative controls.
See [Verification](doc/verification.md) for external tool prerequisites, individual gates, reports and acceptance limits.
Official RVA23 certification and physical signoff are tracked separately from RTL verification.

### Floating-point RTL

The scalar and vector floating-point units are generated from Scala. The
named Verilog parameters describe the elaborated configuration. To change
FLEN or the enabled extensions, regenerate the RTL with a matching JSON
configuration.

For a cycle-by-cycle comparison, enable all scalar and vector floating-point
extensions with FLEN 64 and two vector FMA pipes. Run the following after
building the processor.

```bash
python3 test/fpu_diff.py --rtl result/rtl --count 256
```

The test compiles the reference wrappers and arithmetic library separately.
It compares handshakes on every cycle and payloads whenever valid, including
stalls, exception flags, masks and tags.

## License

Project code uses [MIT](LICENSE); the arithmetic library retains BSD-3-Clause notices. See [REUSE.toml](REUSE.toml).

## Credits

- [CHIPS Alliance Rocket](https://github.com/chipsalliance/rocket-chip): processor architecture and configurable hardware design.
- [CHIPS Alliance T1](https://github.com/chipsalliance/t1): hardware generation and verification workflows.
- [DitDah-E1](https://github.com/vowstar/ditdah-e1): project structure and reproducible configuration workflow.
- [Zaozi](https://github.com/xinpian-tech/zaozi): hardware description framework, Syntheke SoC composition and pinned development tools.
- [RISC-V specifications](https://riscv.org/specifications/ratified/): instruction and privilege contracts.
- [LLVM](https://github.com/llvm/llvm-project), [CIRCT](https://github.com/llvm/circt) and [YosysHQ](https://github.com/YosysHQ): compiler and verification tools.
- [Berkeley HardFloat](https://www.jhauser.us/arithmetic/HardFloat.html): IEEE 754 arithmetic reference for differential tests.
- [RISC-V architectural tests](https://github.com/riscv-non-isa/riscv-arch-test), [Sail](https://github.com/riscv/sail-riscv), [Spike](https://github.com/riscv-software-src/riscv-isa-sim), [RVFI instruction models](https://github.com/YosysHQ/riscv-formal) and [herdtools7](https://github.com/herd/herdtools7): architectural and memory-model checks.
- [Zephyr](https://github.com/zephyrproject-rtos/zephyr): multicore software tests.
