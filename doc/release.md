# Release RTL

<!-- SPDX-FileCopyrightText: 2026 Huang Rui <vowstar@gmail.com> -->
<!-- SPDX-License-Identifier: MIT -->

The [release workflow](../.github/workflows/release.yml) builds seven deterministic SystemVerilog (`.sv`) archives (`DitDahA1` top module) defined in [release/profiles.json](../release/profiles.json) plus `SHA256SUMS`.
All six non-minimal profiles implement the full RVA23S64 mandatory ISA set with `Sv39/Sv48/Sv39x4/Sv48x4/Svade` translation and disable trace, formal layers, hardware trace, and ECC fault injection.

| Profile | Harts | Scenario |
| --- | ---: | --- |
| `minimal` | 1 | Single-issue RV64IMA bare-metal baseline without caches, PMP, or interrupts |
| `embedded-linux` | 1 | 3-issue RVA23S64 + Sv48, RVV 128/128, 256 KiB L2, coherent DMA, JTAG/SBA |
| `quad-linux` | 4 | RVA23S64 + Sv48 CHI-E cluster, RVV 256/128, 256 KiB L2, AXI5, coherent DMA |
| `edge-ai` | 4 | RVA23S64 + Sv48 CHI-E AI cluster, RVV 512/512, 2x FMA, FP16/BF16, 512 KiB L2 |
| `noc-cluster` | 4 | RVA23S64 + Sv48 CHI-E RN-F cluster with SYSCO for an external coherent NoC |
| `accel-host` | 4 | RVA23S64 + Sv48 CHI-E host exposing external RN-F and RN-I peer ports + AXI5 |
| `full` | 16 | 4x4 CHI-E Ring RVA23S64 + Sv48, SYSCO, RVV 256/128, FP16/BF16, AXI5, DMA |

## Memory contract

Every archive runs [replace_memories_fpga.py](../scripts/replace_memories_fpga.py) so raw behavioral `StorageArray` models never ship.
FPGA flows consume the included `READ_FIRST` wrappers listed in `fpga_memory_manifest.json`.
ASIC synthesis flows must replace every listed `StorageArray` module with matching-port foundry SRAM compiler wrappers.

## Preflight and verification

Each built archive is unpacked into a fresh directory, audited for zero path/trace/SVA/StorageArray leaks, and checked with strict `verilator --lint-only` (using [release/hardfloat_lint.vlt](../release/hardfloat_lint.vlt) scoped exclusively to upstream `DitDahA1FloatLibrary.sv` width rules).
Before tagging:

1. Run `nix develop .#release --no-write-lock-file --command reuse lint` and `python3 -m unittest test.test_release`.
2. Verify signoff evidence for the target commit (`make config && make check`, plus `make verify-signoff` after RTL changes).
3. Dispatch a dry run on the default branch with `gh workflow run release.yml --ref main`, which builds and verifies all seven profiles and warms the Nix cache without publishing.

## Publish a version

Sign a strict `vMAJOR.MINOR.PATCH` annotated tag on the tested commit with the maintainer release key:

```sh
git tag -s "$version" "$commit" -m "DitDah-A1 $version"
git verify-tag "$version"
git push --no-follow-tags origin "refs/tags/$version"
```

The publish job creates or resumes a draft release, uploads missing assets, verifies every remote `sha256:` digest including `SHA256SUMS`, rechecks the remote tag object ID, and un-drafts the release.
Verify downloaded archives alongside `SHA256SUMS` with `sha256sum -c SHA256SUMS`.
