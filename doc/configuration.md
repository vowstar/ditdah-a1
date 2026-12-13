# Configuration and integration

<!-- SPDX-FileCopyrightText: 2026 Huang Rui <vowstar@gmail.com> -->
<!-- SPDX-License-Identifier: MIT -->

## Configuration inputs

Generate a complete configuration with `make config`, then edit its `parameters` object.
The `implementation` and `target` sections are regenerated from those parameters.
Partial JSON inputs inherit constructor defaults, which differ from the generated uncached configuration.
Some constructor defaults describe targets rejected by current RTL.
`configure-ditdah-a1 --rtl` checks system RTL constraints; `build-ditdah-a1` validates the selected component's domain.
See [the parameter definitions](../ditdah_a1/src/DitDahA1Parameter.scala) for complete constraints.

Generate an independent component with:

```bash
build-ditdah-a1 --top DitDahA1Core --config result/checked.json --output result/core
```

Other production components include `DitDahA1Frontend`, `DitDahA1Backend`, `DitDahA1Cluster`, `DitDahA1MemoryFabric`, `DitDahA1Plic` and `DitDahA1DmaCoherenceBridge`.
Add `--trace` to retain separate DV bind files (`--no-trace` omits them) and `--formal-layers` to emit separated SVA formal layers under `formal/`.

| Parameter | Supported RTL values |
| --- | --- |
| `hartCount`, `issueWidth` | 1–16 harts, 1–3 issue lanes |
| `physicalAddressBits`, `axiDataBits` | 32–56 address bits; 64/128/256/512 data bits |
| `pmpEntries`, `virtualAddressBits` | 0/16/32 PMP entries (schema also reserves 64). Width 48 (default) enables Sv39/Sv48, 39 enables Sv39, 0 selects Bare |
| `iCacheBytes`, `iCacheWays` | 0 or 8192/16384/32768/65536 bytes per hart; 1/2 ways |
| `dCacheBytes`, `dCacheWays`, `dCacheRefillBytes` | 0 or 8192/16384/32768/65536 bytes per hart; 1/2/4 ways; 8/64-byte refills |
| `dCacheWriteback`, `dCacheWriteAllocate`, `dCacheMshrs` | Optional MOESI writeback, write-allocate, and 1/2/4 MSHRs |
| `loadQueueEntries`, `storeBufferEntries` | 1/2 data-read contexts; 0/4/8-entry STLF store buffer |
| `clusterInterconnect`, `coherentDataBits` | Optional 1–4H ClusterCrossbar + 2×2 ClusterRing/HomeNode (5–16H); 128/256-bit CoherentLink |
| `l2CacheBytes`, `l3CacheBytes`, `enableL2Prefetch` | Shared cache 0/128 KiB, or cluster 4-bank L2 0/128/256/512 KiB with optional stride prefetcher; L3 0/512/1024/2048 KiB (2+ clusters) |
| `axiMemPorts`, `axiWriteSlots`, `enableSplitMmioAxi` | 1/2/4 memory AXI4 ports; 1/2/4 non-blocking write slots; optional split MMIO AXI4 and write combining (legacy fabric) |
| `enableCoherentDmaPort`, `dmaMaxOutstanding` | Optional coherent DMA AXI4 slave port (with `clusterInterconnect`); 1/2/4 outstanding bursts |
| `fabricReadSlots` | 0–4 legacy fabric read slots, subject to client count |
| `tlbEntries`, `iTlbEntries`, `dTlbEntries`, `l2TlbEntries`, `asidBits` | 0/2/4 shared, 0/2/4/8 L1 I/D, 0/16/32 L2 STLB entries; 0/4/9 ASID bits |
| `branchPredictorEntries` | 0/8/16/64/128/256/512 (FBTB/TAGE/BHT/BTB + 8-entry RAS); nonzero requires `enableBranchPrediction` |
| `floatingPointBits`, `hpmCounters` | 0/32/64 FP bits; 0–29 HPM counters (17 microarchitectural events with Sscofpmf) |
| `enableZbc`, `enableZfh`, `enableZfbfmin` | Optional carry-less multiply, full FP16, and BF16 conversions |
| `enableSvnapot`, `enableSvpbmt`, `enableSvinval`, `enableSsnpm`, `enableHypervisorMode` | Optional 64 KiB NAPOT, PBMT, Svinval, host/guest pointer masking, and H (HS/VS/VU) |
| `enableVector`, `vectorVlen`, `vectorDlen`, `vectorQueueEntries` | Optional RVV 1.0 (`ELEN=64`, default false); VLEN 128–2048, DLEN 64–2048 (`DLEN <= VLEN`); 1/4/8-entry vector ROB |
| `vectorMemBits`, `vectorFmaPipes`, `enableZvfh*`, `enableZvfbf*`, `enableZvbb` | 64–512b wide vector memory; 1/2 FMA pipes; optional Zvfhmin/Zvfh, Zvfbfmin/Zvfbfwma, Zvbb (Zvkt enabled with V) |
| `enableSmrnmi`, `enableCacheEcc`, `reriRecords`, `enablePowerControl`, `enablePerHartReset`, `enableDft` | Optional RNMI (`rnmiVector`), SECDED cache ECC, RERI 1.0 (0–8 records), Q-Channel power, per-hart reset fence, DFT hooks |
| `enableJtag`, `triggerCount`, `enableDebugSba`, `enableHwTrace` | Debug 1.0 JTAG/DMI (`jtagIdcode`, `debugBase`), 0/2/4/8 Sdtrig triggers, optional SBA AXI4, and hardware trace ingress |
| `enableAclintSswi`, `enableSupervisorExternalInterrupt`, `asyncTimeTick`, `plicSources`, `plicPriorityBits` | Optional ACLINT SSWI, SEIP pin, async timebase CDC, and PLIC 1.0 (1–1023 sources, 1–8 priority bits) |

The generated default has one M-mode hart, M/A enabled, Bare addressing and AXI128.
Caches, PMP, interrupts, prediction and JTAG are disabled; RAM is 64 KiB at zero with `atomic=false`.
`enableSupervisorMode` requires user mode and interrupts. Paged translation requires supervisor mode.
Translation banks require paged translation. Multiple harts require at least one fabric read slot.
Fabric slots cannot exceed `hartCount * (1 + loadQueueEntries)`; automatic selection uses zero for one hart and two otherwise.

## ISA and execution

The manifest records the selected extensions and instructions; it is not a full-ISA compliance certificate.
M/A, C, F/D, Zba/Zbb/Zbc/Zbs, Zicond/Zimop/Zcb/Zcmop, Zfa/Zfhmin/Zfh/Zfbfmin, Zawrs/Zicbom/Zicboz and counters/timers are configurable.
Zihintpause, Zihintntl, Zicbop and Zkt appear in every core manifest.
Zcb/Zcmop require C; Zfa/Zfhmin/Zfh/Zfbfmin require F; Zawrs requires A.
Zfhmin supplies half-precision transfers and conversions, while Zfh adds full FP16 arithmetic and Zfbfmin adds BF16 conversions.
Shared iterative multiplication takes 64 iterations, or 32 for MULW; long operations retain ownership through completion or cancellation draining.
Floating-point registers, FCSR and FS update at retirement.
Branches recover in EX. Prediction supports static backward/direct-jump prediction and optional FBTB, TAGE/BHT direction predictors, BTB indirect targets and an 8-entry return address stack.
Compressed instructions retain raw encodings with optional RVC wide-fetch parcel alignment. Word-aligned 32-bit instructions use one authorized word snapshot; other 32-bit instructions use separately checked halfword parcels.
Optional RVV 1.0 (`enableVector`, default false) requires `floatingPointBits=64` and adds V, Zvkt and optional Zvfhmin/Zvfh/Zvfbfmin/Zvfbfwma/Zvbb with chained multi-bank VRF execution, optional persistent VTLB, and shared scalar translation/PMP/PMA and coherent cache paths.
Precise vector memory faults retain completed elements and `vstart` across Sv39/Sv48 and Sv39x4/Sv48x4 page boundaries without replaying completed stores or issuing masked-off bus accesses.

## Memory, protection and ordering

Regions define readable, writable, executable, device, atomic and data-cacheable properties.
Normal internal-memory and device accesses retain applicable privilege, translation and protection checks.
Demand instruction permissions apply before cache lookup. Each refill request also requires authorization.
Set `atomic=true` only for readable, writable, non-device memory with exclusive monitoring of every competing writer.
The nine W/D AMOs use AXI exclusive retries and return the old value; SC returns success/failure without retrying.
LR/SC reservations match the physical address and width per hart. Ordered data completion covers all aq/rl combinations.
AMO progress requires eventual bus responses and successful exclusive access; contention can delay all harts.
Bus errors fault; earlier externally visible writes have no rollback guarantee.
FENCE preserves ordered data completion; FENCE.I restarts local instruction fetching and invalidates the private instruction cache.

Ordinary reads retain their instruction owner and complete in order.
Queued AXI read IDs identify transaction slots; serialized accesses retain hart IDs.
Writes, atomics and devices execute exclusively after outstanding response fragments drain.
Unexpected read IDs block new fabric transactions until reset while known reads drain.
Scalar requests remain at most eight bytes across all AXI widths.

`enableMisaligned` defaults to false and splits ordinary integer/FP accesses into separately authorized fragments.
Devices and atomics remain aligned. Fault addresses identify the failing fragment; already completed store bytes can remain visible.
`enableZawrs` defaults to false and uses bounded waits with committed-byte reservation invalidation.
`enableZicbom` flushes 64-byte blocks; `enableZicboz` clears blocks through eight ordinary writes. Both default to false.
Cache management assumes uniform block attributes and that write permission implies read permission; behavior outside those preconditions is UNSPECIFIED.
Cache-management enable checks use execution privilege; memory authorization uses effective data privilege, read-or-write permission and PTE A without requiring D.
`cbo.zero` uses ordinary store authorization, including PTE W/A/D in paged mode.
Cache-management memory faults are store-class faults at the original effective address. Block zeroing is not atomic.

## Caches and translation

The instruction cache is blocking and 1- or 2-way set-associative, with 64-byte lines.
Default refills use authorized four-byte requests. `enableBurstRefill` selects protected 64-byte INCR refills.
Expanded-refill denial or errors fall back to the original demand; accepted error beats drain without installing a partial line.
Data caches use eight-byte sectors, 1/2/4 ways (LRU/tree-PLRU), optional 64-byte refills, optional 1–4 MSHRs and an optional 4/8-entry STLF store buffer.
Write-through stores update hits after completion and do not allocate misses; `dCacheWriteback` adds dirty-byte ownership, optional `dCacheWriteAllocate`, probes and masked writeback.
Ordinary writes invalidate peer copies; atomic service invalidates target-line copies.
With `clusterInterconnect`, 1–4 harts share a 4×4 `ClusterCrossbar` and 4-bank writeback L2 (with optional stride prefetcher); 5–16 harts connect clusters via a bi-directional 2×2 `ClusterRing` and distributed `HomeNode` snoop directory with optional inclusive writeback L3.
`enableCoherentDmaPort` adds a coherent AXI4 slave DMA bridge snooping L1D, L2 and L3; without it, external writers require platform coordination. Persistence across global cold reset is not provided.
Without `clusterInterconnect`, the legacy shared cache is direct-mapped, non-inclusive and write-through without write allocation, with one active read; private caches retain dirty ownership.

Sv39 supports 4 KiB, 2 MiB and 1 GiB leaves. Sv48 adds a fourth level with 512 GiB leaves. Each hart has one walker with S-mode PMP/PMA checks on PTE reads and Svade faults on clear A/D bits.
Local I/D entries clear on satp writes. Shared entries can survive same-mode ASID changes. Changing between Sv39 and Sv48 invalidates every bank.
Where configured, selective SFENCE.VMA handles VA/ASID/global mappings; other configurations invalidate more entries.
Maintenance excludes stale refills while accepted requests drain.
Sv39/A retains one atomic translation when the private data TLB is absent; it also participates in maintenance.
Svnapot, Svpbmt, Svinval and Ssnpm default to false. Svpbmt uses `menvcfg.PBMTE` and preserves leaf attributes through memory service.
NC/IO accesses bypass cache allocation and use exact demands; IO also requires architectural authorization before issuing.
PMP and static access permissions remain independent of page memory types.
Cacheable/noncacheable aliases require `fence iorw,iorw; cbo.flush; fence iorw,iorw` when switching attributes.
SINVAL.VMA uses the existing maintenance service; both invalidation-ordering instructions serialize execution.
Host `senvcfg.PMM` supports encodings 00/10 for PMLEN 0/7; unsupported encodings select zero.
Masking covers effective U-mode explicit data accesses, including MPRV, and is disabled by MXR. The walker checks the effective address against the current mode after pointer masking.
Instruction fetch, page-table reads and translation-maintenance operands retain their original addresses.
Successful PMP writes restart younger execution and clear translation layers while accepted fetches drain.

H adds HLV/HLVX/HSV and guest CSR/trap state. The same walker performs VS translation, G translation of VS page-table reads, and final G translation.
`vsatp` accepts the same modes as `satp`. The corresponding G modes use a 16 KiB root and accept 41-bit (Sv39x4) or 50-bit (Sv48x4) guest physical addresses. VMIDLEN and GEILEN are zero.
HFENCE and enabled HINVAL instructions conservatively invalidate translation banks and exclude stale refills.
Guest explicit data accesses use the applicable host/guest pointer controls. HLVX bypasses masking.
HLVX target translations check PTE X, with separate physical read and execute checks.

## Time and interrupts

`enableInterrupts` exposes per-hart software, timer and external interrupt levels, with optional `enableSupervisorExternalInterrupt`, `enableAclintSswi`, `asyncTimeTick` CDC and `DitDahA1Plic` (PLIC 1.0, 1–1023 sources).
`localInterruptBase` maps protected software/timer registers; `timeTick` supplies their timebase.
`enableCounters` adds cycle/time/instret and counter controls; supervisor mode adds Sscounterenw.
HPM selectors cover 17 microarchitectural events; nonzero `hpmCounters` requires counters and interrupts and adds Sscofpmf/IRQ13.
`enableSmrnmi` adds resumable NMI (`mnscratch`, `mnepc`, `mncause`, `mnstatus`, `mnret`) at `rnmiVector`; `enableCacheEcc` and `reriRecords` add SECDED cache ECC and RERI 1.0 error reporting.
`enableSstc` requires counters, supervisor mode and interrupts and adds stimecmp/STCE.
With H, counter controls include `hcounteren` and `htimedelta`; Sstc adds independent `vstimecmp` and guest timer delivery.
Without local timer registers, enabled system counters require coherent external `timeValue`; enabled standalone Core/Backend counters always require it.
All system harts share the reset vector and receive their index through `mhartid`; standalone integrations must hold `hartId` constant.

## Debug and platform

System `enableJtag` adds TAP/DTM, DMI clock crossing and an execution-based Debug 1.0 subset shared across harts.
It requires an explicit odd unsigned 32-bit `jtagIdcode` and a dedicated aligned, non-overlapping `debugBase` page.
The uncached debug window is reachable only in Debug Mode; ordinary memory retains protection and coherence.
The module supports halt/resume, halt groups (`hawindow`), single-step, abstract register commands, an eight-word Program Buffer, optional Sdtrig triggers (`triggerCount`), optional System Bus Access (`enableDebugSba`) and hardware trace ingress (`enableHwTrace`).
Optional `enablePowerControl` adds Q-Channel handshakes and `enablePerHartReset` adds `HartResetFence` isolation; debug authentication remains unimplemented.
With `enableJtag`, Core and Backend builds expose `DebugHartPort`; they do not instantiate a complete JTAG transport.
`reset` resets debug and processor state. `systemReset` and `ndmreset` reset processor/fabric state while preserving the debug transport/module.
Reset attached AXI peers with `systemResetActive`, the same non-debug reset domain.

[The platform builder](../scripts/build_platform.py) uses [software/platform.json](../software/platform.json) for boot storage, RAM and UART TX.
Supply `--clock-hz` and an explicit `--jtag-idcode`; the default timebase is 1 MHz and baud rate is 115200.
Clock frequency must be divisible by the timebase, and rounded serial timing must satisfy the builder's baud-error check.
The default platform has 512 KiB RAM at `0x80000000`; its UART TX is not a general-purpose serial controller.

Set `JTAG_IDCODE` to the integration's explicit IDCODE before running:

```bash
: "${JTAG_IDCODE:?Set the integration IDCODE}"
python3 scripts/build_platform.py --clock-hz 10000000 --jtag-idcode "$JTAG_IDCODE" --output result/platform
```

`result/platform` contains the processor/platform RTL, `filelist.f`, processor configuration and platform `manifest.json`.
