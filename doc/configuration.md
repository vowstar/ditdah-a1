# Configuration and integration

<!-- SPDX-FileCopyrightText: 2026 Huang Rui <vowstar@gmail.com> -->
<!-- SPDX-License-Identifier: MIT -->

## Configuration inputs

Generate a configuration with `make config` and edit its `parameters` object; `implementation` and `target` are regenerated from it.
Partial JSON inputs inherit constructor defaults, which differ from the generated uncached default and include target values rejected by current RTL.
`configure-ditdah-a1 --rtl` checks system RTL constraints, while `build-ditdah-a1` validates the selected component (see [DitDahA1Parameter.scala](../ditdah_a1/src/DitDahA1Parameter.scala)).

Generate an independent component with:

```bash
build-ditdah-a1 --top DitDahA1Core --config result/checked.json --output result/core
```

Other production tops include `DitDahA1Frontend`, `DitDahA1Backend`, `DitDahA1Cluster`, `DitDahA1MemoryFabric`, `DitDahA1Plic` and `DitDahA1DmaCoherenceBridge`.
Use `--trace`/`--no-trace` to control separate DV bind files and `--formal-layers` to emit separated SVA formal layers under `formal/`.

| Parameter | Supported RTL values |
| --- | --- |
| `hartCount`, `issueWidth` | 1–16 harts, 1–3 issue lanes |
| `physicalAddressBits`, `axiDataBits` | 32–56 address bits; 64/128/256/512 data bits |
| `pmpEntries`, `virtualAddressBits` | 0/16/32 PMP entries (schema reserves 64); 48 (Sv39/Sv48), 39 (Sv39), or 0 (Bare) |
| `iCacheBytes`, `iCacheWays` | 0 or 8/16/32/64 KiB per hart; 1/2 ways |
| `dCacheBytes`, `dCacheWays`, `dCacheRefillBytes` | 0 or 8/16/32/64 KiB per hart; 1/2/4 ways; 8/64-byte refills |
| `dCacheWriteback`, `dCacheWriteAllocate`, `dCacheMshrs`, `dCacheWritebackBufferEntries` | Optional MOESI writeback, write-allocate, 1/2/4/6/8 MSHRs, and 0/2/4-entry 64-byte WBB |
| `loadQueueEntries`, `storeBufferEntries` | 1/2/4/6/8 data-read contexts (non-blocking scoreboard for `> 2`); 0/4/8-entry STLF store buffer |
| `clusterInterconnect`, `coherentDataBits` | Optional 1–4-hart ClusterCrossbar + 2×2 ClusterRing/HomeNode (5–16 harts); 128/256-bit CoherentLink |
| `chiInterconnect`, `chiTopology`, `chiPipelineStages`, `chiLCreditDepth` | Optional AMBA 5 CHI Issue E fabric (`Crossbar`/`Ring`, 0–4 stages, 2–15 L-Credits `>= 2*stages+2`, 256-bit) |
| `externalChiMode`, `externalChiPeerRnf`, `externalChiPeerRni`, `externalChiNodeId` | Optional external CHI-E port: `None`, `ExposeRnf` (`NodeID` 0–3), `ExposeCoherentPeer` (RN-F/RN-I), or `ExposeSnf` |
| `externalAxi5`, `axi5Atomic`, `axi5Wakeup`, `axi5Poison` | Optional AXI5 L1 memory port (`chiInterconnect` only): `AWATOP` atomics, `AWAKEUP`, and optional `WPOISON`/`RPOISON` |
| `l2CacheBytes`, `l3CacheBytes`, `enableL1IPrefetch`, `enableL1DPrefetch`, `enableL2Prefetch` | Legacy shared 0/128 KiB, or cluster 4-bank L2 0/128/256/512 KiB; optional L1I/L1D/L2 prefetchers; L3 0/512/1024/2048/4096 KiB (single or multi-cluster, non-CHI) |
| `axiMemPorts`, `axiWriteSlots`, `enableSplitMmioAxi` | 1/2/4 memory AXI4 ports; 1/2/4 non-blocking write slots; optional split MMIO AXI4 and legacy write combining |
| `enableCoherentDmaPort`, `dmaMaxOutstanding` | Optional coherent DMA AXI4 slave port (requires `clusterInterconnect`); 1/2/4 outstanding bursts |
| `fabricReadSlots` | 0–8 legacy fabric read slots, bounded by `hartCount * (1 + max(loadQueueEntries, dCacheMshrs))` |
| `tlbEntries`, `iTlbEntries`, `dTlbEntries`, `l2TlbEntries`, `pwcEntries`, `asidBits` | 0/2/4 shared, 0/2/4/8/16 L1 I/D, 0/16/32/512/1024 L2 STLB, 0/16/32 PWC entries; 0/4/9 ASID bits |
| `branchPredictorEntries` | 0/8/16/64/128/256/512 (FBTB/TAGE/loop/ITTAGE/BHT/BTB + 16-entry RAS); nonzero requires `enableBranchPrediction` |
| `floatingPointBits`, `hpmCounters` | 0/32/64 FP bits; 0–29 HPM counters (17 microarchitectural events with Sscofpmf) |
| `enableZbc`, `enableZfh`, `enableZfbfmin` | Optional carry-less multiply, full FP16 arithmetic, and BF16 conversions |
| `enableSvnapot`, `enableSvpbmt`, `enableSvinval`, `enableSsnpm`, `enableHypervisorMode` | Optional 64 KiB NAPOT, PBMT, Svinval, host/guest pointer masking, and H (HS/VS/VU, Smstateen/Ssstateen) |
| `enableVector`, `vectorVlen`, `vectorDlen`, `vectorQueueEntries` | Optional RVV 1.0 (`ELEN=64`, default false); VLEN 128–2048, DLEN 64–2048 (`DLEN <= VLEN`); 1/4/8-entry vector ROB |
| `vectorMemBits`, `vectorFmaPipes`, `enableZvfh*`, `enableZvfbf*`, `enableZvbb` | 64–512b vector memory (`<= DLEN`); 1/2 FMA pipes; optional Zvfhmin/Zvfh, Zvfbfmin/Zvfbfwma, Zvbb (Zvkt enabled with V) |
| `enableSmrnmi`, `enableCacheEcc`, `reriRecords`, `enablePowerControl`, `enablePerHartReset`, `enableDft` | Optional RNMI (`rnmiVector`), SECDED cache ECC, RERI 1.0 (0–8 records), Q-Channel power, per-hart reset fence, DFT hooks |
| `enableChiSysco`, `enableAlwaysOnClock`, `enableBootStraps`, `enableCoreStatus` | Optional CHI SYSCO coherence join/leave, always-on reset/power clock, runtime boot-vector straps, and core status outputs |
| `enableJtag`, `triggerCount`, `enableDebugSba`, `enableHwTrace` | Debug 1.0 JTAG/DMI (`jtagIdcode`, `debugBase`), 0/2/4/8 Sdtrig triggers, optional SBA AXI4, and hardware trace ingress |
| `enableAclintSswi`, `enableSupervisorExternalInterrupt`, `asyncTimeTick`, `plicSources`, `plicPriorityBits` | Optional ACLINT SSWI, SEIP pin, async timebase CDC, and PLIC 1.0 (1–1023 sources, 1–8 priority bits) |

The generated default has one single-issue M/S/U hart with M/A, interrupts, and Sv39/Sv48 translation (resetting in M-mode/Bare), AXI128, 64 KiB RAM at zero (`atomic=false`), and caches, PMP, prediction, vector unit and JTAG disabled.
`enableSupervisorMode` requires user mode and interrupts; paged translation requires supervisor mode, and translation banks require paged translation.
Multiple harts require at least one fabric read slot; automatic selection uses two for multiple harts, `min(8, max(loadQueueEntries, dCacheMshrs) + 1)` for single-hart writeback with multi-entry LQ/MSHR, and zero otherwise.

## ISA and execution

The manifest records selected extensions and instructions; it is not an official compliance certificate.
M/A, C, F/D, Zba/Zbb/Zbc/Zbs, Zicond/Zimop/Zcb/Zcmop, Zfa/Zfhmin/Zfh/Zfbfmin, Zawrs/Zicbom/Zicboz and counters/timers are configurable; Zihintpause, Zihintntl, Zicbop and Zkt are always present.
Zcb/Zcmop require C; Zfa/Zfhmin/Zfh/Zfbfmin require F; Zawrs requires A.
Multiplication uses a 2-cycle Radix-4 Booth/Wallace unit and division uses an early-exit Radix-16 SRT divider; long operations retain ownership through completion or cancellation draining, and FP registers, FCSR and FS update at retirement.
Branches recover in EX; prediction supports static backward/direct-jump prediction plus optional FBTB, TAGE/BHT, loop predictor, ITTAGE/BTB indirect targets and a 16-entry RAS.
Compressed instructions retain raw encodings with optional RVC wide-fetch alignment; word-aligned 32-bit instructions use one authorized word snapshot while unaligned 32-bit instructions check halfword parcels separately.
Optional RVV 1.0 (`enableVector`, requires `floatingPointBits=64`) adds V, Zvkt and optional Zvfh*/Zvfbf*/Zvbb with chained multi-bank VRF execution, optional persistent VTLB and shared scalar translation/PMP/PMA and coherent cache paths.
Precise vector memory faults preserve completed elements and `vstart` across Sv39/Sv48 and Sv39x4/Sv48x4 page boundaries without replaying completed stores or issuing masked-off bus accesses.

## Memory, protection and ordering

Regions define readable, writable, executable, device, atomic and data-cacheable properties; normal internal-memory and device paths retain full privilege, translation and protection checks.
Demand instruction permissions apply before cache lookup, and each refill requires authorization.
Set `atomic=true` only for readable, writable, non-device memory with exclusive monitoring of every competing writer.
W/D AMOs use AXI exclusive retries and return the old value; SC returns success/failure without retrying, and LR/SC reservations track physical address and width per hart.
Ordered data completion covers all aq/rl combinations; AMO progress requires eventual bus responses and exclusive success, and bus errors fault without rolling back earlier externally visible writes.
FENCE preserves ordered data completion; FENCE.I restarts local instruction fetch and invalidates the private instruction cache.

Ordinary reads retain their instruction owner and complete in order; queued AXI read IDs identify transaction slots, serialized accesses retain hart IDs, and writes/atomics/devices execute exclusively after outstanding response fragments drain.
Unexpected read IDs block new fabric transactions until reset while known reads drain; scalar requests remain at most eight bytes across all AXI widths.

`enableMisaligned` (default false) splits ordinary integer/FP accesses into separately authorized fragments while devices and atomics remain aligned; faults report the failing fragment and completed store bytes can remain visible.
`enableZawrs` (default false) uses bounded waits with committed-byte reservation invalidation; `enableZicbom` flushes 64-byte blocks and `enableZicboz` clears blocks with eight ordinary non-atomic writes (both default false).
Cache management assumes uniform block attributes and that write permission implies read permission (behavior outside those preconditions is UNSPECIFIED).
CMO enable checks use execution privilege; memory authorization uses effective data privilege, read-or-write permission and PTE A (without requiring D), while `cbo.zero` uses ordinary store authorization (including W/A/D); CMO faults are store-class at the original effective address.

## Caches and translation

The blocking 1- or 2-way L1I uses 64-byte lines with authorized 4-byte refills or optional protected 64-byte INCR refills (`enableBurstRefill`); denied/errored expanded refills fall back to the original demand and accepted error beats drain without installing a partial line.
L1D uses 8-byte sectors, 1/2/4 ways (LRU/tree-PLRU), optional 64-byte refills, 1–8 MSHRs, optional 0/2/4-entry 64-byte writeback buffer and an optional 4/8-entry STLF store buffer.
Write-through stores update hits after completion without write allocation; `dCacheWriteback` adds dirty-byte ownership, optional `dCacheWriteAllocate`, probes and masked writeback, with ordinary writes and atomics invalidating peer copies.
With `clusterInterconnect`, 1–4 harts share a `ClusterCrossbar` and 4-bank writeback L2 (optional stride prefetcher), and 5–16 harts connect clusters via either a 2×2 `ClusterRing` + distributed `HomeNode` directory (optional inclusive writeback L3) or standard AMBA 5 CHI Issue E (`chiInterconnect`, `Crossbar` or `Ring` topology, configurable L-Credit pipelining, DCT and DMT, assembled via Syntheke).
`chiInterconnect` requires `clusterInterconnect`, `coherentDataBits=256`, writeback L1D, `axiMemPorts=1`, `l3CacheBytes=0` and `!enableJtag`.
Optional `externalChiMode` exports a cluster RN-F (`ExposeRnf`), external coherent RN-F/RN-I peer ports (`ExposeCoherentPeer`), or the SN-F memory port (`ExposeSnf`); `externalAxi5` upgrades the memory bus to AXI5 L1 (`AWATOP`, `AWAKEUP`, optional poison).
`enableCoherentDmaPort` adds a coherent AXI4 slave DMA bridge snooping L1D/L2/L3 (or RN-I on CHI); without it, external writers need platform coordination, and dirty data is not preserved across cold reset.
Without `clusterInterconnect`, the legacy shared cache is 128 KiB direct-mapped, non-inclusive and write-through without write allocation, with one active read.

Sv39 (4 KiB/2 MiB/1 GiB leaves) and Sv48 (adding 512 GiB leaves) share one walker per hart with S-mode PMP/PMA checks on PTE reads and Svade faults on clear A/D bits.
Local I/D entries clear on `satp` writes, shared entries can survive same-mode ASID changes, and switching Sv39/Sv48 invalidates every bank; selective `SFENCE.VMA` handles VA/ASID/global mappings where configured and excludes stale refills while draining.
Sv39/A retains one atomic translation when L1 dTLB is absent and includes it in maintenance.
Svnapot, Svpbmt, Svinval and Ssnpm default to false. Svpbmt (`menvcfg.PBMTE`) preserves leaf attributes: NC/IO bypass cache allocation with exact demands (IO also waits for architectural authorization), independent of PMP/static permissions, and cacheable/noncacheable aliases require `fence iorw,iorw; cbo.flush; fence iorw,iorw`.
`SINVAL.VMA` uses existing maintenance and invalidation-ordering instructions serialize execution.
Host `senvcfg.PMM` supports encodings `00`/`10` (PMLEN 0/7; others select 0) for effective U-mode explicit data accesses (including MPRV, disabled by MXR); fetch, PTE reads and maintenance operands keep original addresses, and successful PMP writes restart younger execution and clear translation banks.

H adds HLV/HLVX/HSV and guest CSR/trap state; the walker performs VS translation, G translation of VS PTE reads and final G translation (`vsatp` matches `satp`; Sv39x4/Sv48x4 use a 16 KiB root and 41/50-bit GPA; VMIDLEN and GEILEN are zero).
HFENCE/HINVAL conservatively invalidate translation banks and exclude stale refills; guest explicit data accesses apply host/guest pointer masking while HLVX bypasses masking and checks PTE X plus physical read and execute permissions.

## Time and interrupts

`enableInterrupts` exposes per-hart software, timer and external interrupt lines, with optional `enableSupervisorExternalInterrupt`, `enableAclintSswi`, `asyncTimeTick` CDC and `DitDahA1Plic` (PLIC 1.0, 1–1023 sources).
`localInterruptBase` maps protected software/timer registers clocked by `timeTick`; without local timers (or in standalone Core/Backend builds), enabled counters require coherent external `timeValue`.
`enableCounters` adds cycle/time/instret (plus Sscounterenw in S-mode); nonzero `hpmCounters` requires counters and interrupts and adds 17 microarchitectural events with Sscofpmf/IRQ13.
`enableSmrnmi` adds resumable NMI at `rnmiVector`; `enableCacheEcc` and `reriRecords` add SECDED cache ECC and RERI 1.0 error reporting.
`enableSstc` requires counters, supervisor mode and interrupts and adds `stimecmp`/STCE (plus `hcounteren`, `htimedelta` and `vstimecmp` with H).
All system harts share the reset vector and receive `mhartid`; standalone integrations must hold `hartId` constant.

## Debug and platform

System `enableJtag` adds TAP/DTM, DMI clock crossing and a shared execution-based Debug 1.0 subset requiring an explicit odd unsigned 32-bit `jtagIdcode` and an aligned, non-overlapping `debugBase` page.
The uncached debug window is reachable only in Debug Mode; features include halt/resume, halt groups (`hawindow`), single-step, abstract register commands, an 8-word Program Buffer, optional Sdtrig triggers (`triggerCount`), SBA (`enableDebugSba`) and hardware trace ingress (`enableHwTrace`).
Optional `enablePowerControl` adds Q-Channel handshakes and `enablePerHartReset` adds `HartResetFence` isolation; debug authentication is unimplemented.
Standalone Core/Backend builds with `enableJtag` expose `DebugHartPort` without a JTAG transport.
`reset` resets debug and processor state; `systemReset` and `ndmreset` reset processor/fabric state while preserving debug, and attached AXI peers must follow `systemResetActive`.

[The platform builder](../scripts/build_platform.py) uses [software/platform.json](../software/platform.json) (512 KiB RAM at `0x80000000`, boot storage, non-general-purpose UART TX; default 1 MHz timebase, 115200 baud).
Supply `--clock-hz` (divisible by timebase and within the baud-error limit) and an explicit `--jtag-idcode`:

```bash
: "${JTAG_IDCODE:?Set the integration IDCODE}"
python3 scripts/build_platform.py --clock-hz 10000000 --jtag-idcode "$JTAG_IDCODE" --output result/platform
```

`result/platform` contains processor/platform RTL, `filelist.f`, processor configuration and platform `manifest.json`.
