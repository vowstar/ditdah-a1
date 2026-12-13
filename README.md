# DitDah-A1

DitDah-A1 is a configurable 64-bit RISC-V processor with up to sixteen coherent harts.
It uses an eight-stage, in-order pipeline with one to three issue lanes.

## Architecture

![DitDah-A1 64-bit RISC-V superscalar core and coherent multi-hart SoC architecture](doc/ditdah_a1_microarchitecture.drawio.svg)

## Features

| Component | Current implementation |
| --- | --- |
| ISA | RV64I/Zicsr/Zifencei with optional M/A/C/F/D, Zba/b/c/s, Zfh/Zfbfmin/Zfa, Zicond/Zimop/Zcb/Zcmop, Zawrs, Zicbo*, and RVV 1.0 (V, Zvfh/min, Zvfbfmin/wma, Zvbb, Zvkt) |
| Execution | 1–3 issue in-order scalar core (FBTB/TAGE/RAS, RVC wide fetch, 0/4/8-entry STLF store buffer); optional chained RVV 1.0 (VLEN 128–2048, DLEN 64–2048, ELEN=64) |
| Privilege | M, optional M/U, M/S/U, H (HS/VS/VU), Smrnmi, Sstc, Sscofpmf (17 HPM events); Bare, Sv39, Sv48 (default max), Svade, Sv39x4/Sv48x4 with I/D TLB and L2 STLB |
| Protection | 0, 16, or 32 PMP entries per hart (including internal memory and device paths); optional SECDED cache ECC, RERI 1.0, and per-hart reset fence |
| Memory | Private L1I/L1D (MOESI WB/WA, 1–4 MSHRs), 1–4H ClusterCrossbar + 4-bank L2 (optional stride prefetcher), optional 2×2 ClusterRing + HomeNode directory and L3 |
| Interfaces | 1–4× Memory AXI4 (64–512b), optional split MMIO AXI4, Coherent DMA AXI4, ACLINT/PLIC 1.0, JTAG Debug 1.0 (SBA, Sdtrig, HW trace), Q-Channel power |

The default uses one single-issue, M-mode hart with M/A, Bare addressing, and no caches, PMP, interrupts, vector unit or JTAG.
Atomic accesses require a qualified memory region and end-to-end exclusive monitoring.
Optional Svnapot, Svpbmt, Svinval and host/guest pointer masking extend the supervisor memory system.
All mandatory RVA23S64 ISA extensions are engineering verified in a single unified configuration (Sv39 and Sv48 implemented; Sv57 is not implemented).

See the [system top](ditdah_a1/src/DitDahA1.scala), [core](ditdah_a1/src/DitDahA1Core.scala) and [parameters](ditdah_a1/src/DitDahA1Parameter.scala).

## Build

Use Nix with flakes enabled. Run these commands from the repository root:

```bash
nix develop
make config
make check
configure-ditdah-a1 --rtl --config result/ditdah_a1_config.json --output result/checked.json
build-ditdah-a1 --config result/checked.json --output result/rtl
```

`result/rtl` contains SystemVerilog, `filelist.f` and the selected configuration in `ditdah_a1_config.json`.
Pass `--formal-layers` to emit separated SystemVerilog formal bind files under `result/rtl/formal/`; omit `--trace` with `--no-trace`.
Replace behavioral `StorageArray` modules with FPGA primitives via [replace_memories_fpga.py](scripts/replace_memories_fpga.py) before synthesis.
`make rtl` independently generates the default configuration; it does not read the output of `make config`.
Software and external-debug tests need additional tools listed in [Verification](doc/verification.md).

## Configuration and integration

Edit the generated configuration's `parameters` object, then pass the file explicitly with `--config`.
Without `--rtl`, the configuration command checks the parameter schema, which also describes unimplemented target values.
The builder validates the selected system or component before generating RTL.

[Configuration](doc/configuration.md) documents supported values, memory requirements, fault behavior and integration contracts.
System JTAG needs an explicit `jtagIdcode` and `debugBase`; attached AXI peers must follow the `systemResetActive` reset domain.
With `enableJtag`, standalone Core and Backend builds expose a debug execution interface instead of JTAG pins.

## Verification

```bash
make verify-simulation  # scalar and multicore RTL checks
make verify-signoff     # full hardware verification campaign
```

The campaign includes software, protocol checks, separated formal-layer SVA properties, logic-depth gates and negative controls; its runtime depends on configuration and workload.
See [Verification](doc/verification.md) for prerequisites, individual gates, reports and acceptance limits.
Official RVA23 certification and physical signoff are tracked separately from RTL verification.

## License

Project code uses [MIT](LICENSE); the arithmetic library retains BSD-3-Clause notices. See [REUSE.toml](REUSE.toml).

## Credits

- [CHIPS Alliance Rocket](https://github.com/chipsalliance/rocket-chip): processor architecture and configurable hardware design.
- [CHIPS Alliance T1](https://github.com/chipsalliance/t1): hardware generation and verification workflows.
- [DitDah-E1](https://github.com/vowstar/ditdah-e1): project structure and reproducible configuration workflow.
- [Zaozi](https://github.com/xinpian-tech/zaozi): hardware description framework and pinned development tools.
- [RISC-V specifications](https://riscv.org/specifications/ratified/): instruction and privilege contracts.
- [LLVM](https://github.com/llvm/llvm-project), [CIRCT](https://github.com/llvm/circt) and [YosysHQ](https://github.com/YosysHQ): compiler and verification tools.
- [Berkeley HardFloat](https://www.jhauser.us/arithmetic/HardFloat.html): IEEE 754 arithmetic.
- [RISC-V architectural tests](https://github.com/riscv-non-isa/riscv-arch-test), [Sail](https://github.com/riscv/sail-riscv), [Spike](https://github.com/riscv-software-src/riscv-isa-sim), [RVFI instruction models](https://github.com/YosysHQ/riscv-formal) and [herdtools7](https://github.com/herd/herdtools7): architectural and memory-model checks.
- [Zephyr](https://github.com/zephyrproject-rtos/zephyr): multicore software tests.
