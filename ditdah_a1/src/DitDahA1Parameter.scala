// SPDX-FileCopyrightText: 2026 Huang Rui <vowstar@gmail.com>
// SPDX-License-Identifier: MIT
package com.vowstar.ditdah.a1

import me.jiuyang.zaozi.Parameter

case class DitDahA1Parameter(
  resetVector: BigInt = BigInt(0),
  hartCount: Int = 1,
  fabricReadSlots: Option[Int] = None,
  physicalAddressBits: Int = 56,
  virtualAddressBits: Int = 48,
  tlbEntries: Int = 0,
  iTlbEntries: Int = 0,
  dTlbEntries: Int = 0,
  l2TlbEntries: Int = 0,
  pwcEntries: Int = 0,
  asidBits: Int = 0,
  iCacheBytes: Int = 32768,
  iCacheWays: Int = 1,
  dCacheBytes: Int = 32768,
  dCacheWays: Int = 1,
  dCacheRefillBytes: Int = 8,
  dCacheWriteback: Boolean = false,
  dCacheWriteAllocate: Boolean = false,
  dCacheWritebackBufferEntries: Option[Int] = None,
  dCacheMshrs: Int = 1,
  storeBufferEntries: Int = 0,
  l2CacheBytes: Int = 262144,
  l3CacheBytes: Int = 0,
  clusterInterconnect: Boolean = false,
  chiInterconnect: Boolean = false,
  chiTopology: String = "Crossbar",
  chiPipelineStages: Int = 1,
  chiLCreditDepth: Int = 4,
  externalChiMode: String = "None",
  externalChiPeerRnf: Boolean = false,
  externalChiPeerRni: Boolean = false,
  externalChiNodeId: Int = 0,
  enableChiSysco: Boolean = false,
  axiNonSecure: Boolean = false,
  externalAxi5: Boolean = false,
  axi5Atomic: Boolean = true,
  axi5Wakeup: Boolean = true,
  axi5Poison: Boolean = false,
  coherentDataBits: Int = 256,
  axiDataBits: Int = 128,
  enableSplitMmioAxi: Boolean = false,
  enableAxiWriteCombine: Boolean = false,
  axiMemPorts: Int = 1,
  axiWriteSlots: Int = 1,
  enableCoherentDmaPort: Boolean = false,
  dmaMaxOutstanding: Int = 1,
  enableL1IPrefetch: Boolean = false,
  enableL1DPrefetch: Boolean = false,
  enableL2Prefetch: Boolean = false,
  pmpEntries: Int = 16,
  issueWidth: Int = 1,
  loadQueueEntries: Int = 1,
  enableM: Boolean = true,
  enableA: Boolean = true,
  enableZawrs: Boolean = false,
  enableZicboz: Boolean = false,
  enableZicbom: Boolean = false,
  enableMisaligned: Boolean = false,
  enableC: Boolean = false,
  floatingPointBits: Int = 0,
  enableZba: Boolean = false,
  enableZbb: Boolean = false,
  enableZbc: Boolean = false,
  enableZbs: Boolean = false,
  enableZicond: Boolean = false,
  enableZimop: Boolean = false,
  enableZcb: Boolean = false,
  enableZcmop: Boolean = false,
  enableZfa: Boolean = false,
  enableZfhmin: Boolean = false,
  enableZfh: Boolean = false,
  enableZfbfmin: Boolean = false,
  enableVector: Boolean = false,
  vectorVlen: Int = 512,
  vectorDlen: Int = 512,
  vectorQueueEntries: Int = 8,
  vectorMemBits: Int = 256,
  vectorFmaPipes: Int = 1,
  enableZvfhmin: Boolean = false,
  enableZvfh: Boolean = false,
  enableZvfbfmin: Boolean = false,
  enableZvfbfwma: Boolean = false,
  enableZvbb: Boolean = false,
  enableCounters: Boolean = false,
  hpmCounters: Int = 0,
  enableSstc: Boolean = false,
  enableInterrupts: Boolean = false,
  enableUserMode: Boolean = false,
  enableSupervisorMode: Boolean = false,
  enableHypervisorMode: Boolean = false,
  enableSvinval: Boolean = false,
  enableSvpbmt: Boolean = false,
  enableSvnapot: Boolean = false,
  enableSsnpm: Boolean = false,
  enableBurstRefill: Boolean = false,
  enableBranchPrediction: Boolean = false,
  branchPredictorEntries: Int = 0,
  enableTrace: Boolean = false,
  enableFormalLayers: Boolean = false,
  enableJtag: Boolean = false,
  triggerCount: Int = 0,
  enableDebugSba: Boolean = false,
  enableHwTrace: Boolean = false,
  jtagIdcode: Option[Long] = None,
  debugBase: Option[BigInt] = None,
  localInterruptBase: Option[BigInt] = None,
  enableSupervisorExternalInterrupt: Boolean = false,
  enableAclintSswi: Boolean = false,
  asyncTimeTick: Boolean = false,
  enableExternalResetVector: Boolean = false,
  enableHartStatusPins: Boolean = false,
  enableSmrnmi: Boolean = false,
  rnmiVector: BigInt = BigInt(0),
  enableCacheEcc: Boolean = false,
  reriRecords: Int = 0,
  enablePowerControl: Boolean = false,
  enableAlwaysOnClock: Boolean = false,
  enableBootStraps: Boolean = false,
  enableCoreStatus: Boolean = false,
  enablePerHartReset: Boolean = false,
  enableDft: Boolean = false,
  plicSources: Int = 16,
  plicPriorityBits: Int = 3,
  memoryRegions: Seq[MemoryRegion] = Seq(MemoryRegion())
) extends Parameter:
  private def powerOfTwo(value: Int): Boolean = value > 0 && (value & (value - 1)) == 0

  require(hartCount >= 1 && hartCount <= 16, "hartCount must be between 1 and 16")
  require(Set(0, 2, 4, 8).contains(triggerCount), "triggerCount must be 0, 2, 4, or 8")
  require(!enableDebugSba || enableJtag, "Debug SBA requires enableJtag")
  require(jtagIdcode.forall(id => id > 0 && id <= 0xffffffffL && (id & 1) == 1), "JTAG IDCODE must be an odd unsigned 32-bit value")
  debugBase.foreach { base =>
    require(base >= 0 && (base & 4095) == 0 && base + 4096 <= (BigInt(1) << physicalAddressBits), "Debug window must be a physical aligned page")
    require(memoryRegions.forall(r => base + 4096 <= r.base || base >= r.base + r.size), "Debug window must not overlap ordinary memory")
  }
  require(fabricReadSlots.forall(n => n >= 0 && n <= 8), "fabricReadSlots must be between zero and eight")
  require(physicalAddressBits >= 32 && physicalAddressBits <= 56, "physicalAddressBits must be between 32 and 56")
  require(Set(0, 39, 48).contains(virtualAddressBits), "virtualAddressBits must select Bare, Sv39 or Sv48")
  require(Set(0, 2, 4).contains(tlbEntries), "tlbEntries must be zero, two or four")
  require(Set(0, 2, 4, 8, 16).contains(iTlbEntries), "iTlbEntries must be zero, two, four, eight or sixteen")
  require(Set(0, 2, 4, 8, 16).contains(dTlbEntries), "dTlbEntries must be zero, two, four, eight or sixteen")
  require(Set(0, 16, 32, 512, 1024).contains(l2TlbEntries), "l2TlbEntries must be zero, 16, 32, 512, or 1024")
  require(Set(0, 16, 32).contains(pwcEntries), "pwcEntries must be zero, 16, or 32")
  require(Set(0, 4, 9).contains(asidBits), "asidBits must be zero, four or nine")
  require(resetVector >= 0 && resetVector < (BigInt(1) << physicalAddressBits), "resetVector must fit the physical address space")
  require((resetVector & 1) == 0, "resetVector must be halfword aligned")
  require(iCacheBytes == 0 || (powerOfTwo(iCacheBytes) && iCacheBytes >= 8192 && iCacheBytes <= 65536), "iCacheBytes must be a power of two between 8192 and 65536")
  require(Set(1, 2).contains(iCacheWays), "iCacheWays must be one or two")
  require(dCacheBytes == 0 || (powerOfTwo(dCacheBytes) && dCacheBytes >= 8192 && dCacheBytes <= 65536), "dCacheBytes must be a power of two between 8192 and 65536")
  require(Set(1, 2, 4).contains(dCacheWays), "dCacheWays must be one, two or four")
  require(Set(8, 64).contains(dCacheRefillBytes), "dCacheRefillBytes must be eight or sixty-four")
  require(Set(1, 2, 4, 6, 8).contains(dCacheMshrs), "dCacheMshrs must be one, two, four, six or eight")
  require(dCacheWritebackBufferEntries.forall(n => n == 0 || n == 2 || n == 4), "dCacheWritebackBufferEntries must be zero, two or four")
  require(Set(0, 4, 8).contains(storeBufferEntries), "storeBufferEntries must be zero, four or eight")
  require(l2CacheBytes == 0 || (powerOfTwo(l2CacheBytes) && l2CacheBytes >= 131072 && l2CacheBytes <= 8388608), "l2CacheBytes must be zero or a power of two between 131072 and 8388608")
  require(l3CacheBytes == 0 || (powerOfTwo(l3CacheBytes) && l3CacheBytes >= 524288 && l3CacheBytes <= 4194304), "l3CacheBytes must be zero or a power of two between 524288 and 4194304")
  require(Set(128, 256).contains(coherentDataBits), "coherentDataBits must be 128 or 256")
  require(chiTopology == "Crossbar" || chiTopology == "Ring", "chiTopology must be Crossbar or Ring")
  require(chiPipelineStages >= 0 && chiPipelineStages <= 4, "chiPipelineStages must be between 0 and 4")
  require(chiLCreditDepth >= 2 && chiLCreditDepth <= 15, "chiLCreditDepth must be between 2 and 15")
  require(chiLCreditDepth >= 2 * chiPipelineStages + 2, "chiLCreditDepth must be at least 2 * chiPipelineStages + 2")
  require(Set("None", "ExposeRnf", "ExposeCoherentPeer", "ExposeSnf").contains(externalChiMode),
    "externalChiMode must be None, ExposeRnf, ExposeCoherentPeer, or ExposeSnf")
  require(!(externalChiPeerRnf || externalChiPeerRni) || externalChiMode == "ExposeCoherentPeer",
    "External CHI peer ports require externalChiMode == ExposeCoherentPeer")
  require(externalChiMode != "ExposeCoherentPeer" || externalChiPeerRnf || externalChiPeerRni,
    "ExposeCoherentPeer requires externalChiPeerRnf or externalChiPeerRni")
  require(externalChiNodeId >= 0 && externalChiNodeId <= 3,
    "externalChiNodeId must be in [0, 3] to match 2-bit clusterId / mhartid encoding")
  require(externalChiNodeId == 0 || externalChiMode == "ExposeRnf",
    "Non-zero externalChiNodeId requires externalChiMode == ExposeRnf")
  require(!enableChiSysco || chiInterconnect,
    "enableChiSysco requires chiInterconnect")
  require(Set(64, 128, 256, 512).contains(axiDataBits), "axiDataBits must be 64, 128, 256, or 512")
  require(Set(1, 2, 4).contains(axiMemPorts), "axiMemPorts must be 1, 2, or 4")
  require(Set(1, 2, 4).contains(axiWriteSlots), "axiWriteSlots must be 1, 2, or 4")
  require(Set(1, 2, 4).contains(dmaMaxOutstanding), "dmaMaxOutstanding must be 1, 2, or 4")
  require(Set(0, 16, 32, 64).contains(pmpEntries), "pmpEntries must be 0, 16, 32 or 64")

  require(Set(1, 2, 4, 6, 8).contains(loadQueueEntries), "loadQueueEntries must be one, two, four, six or eight")
  require(hpmCounters >= 0 && hpmCounters <= 29, "hpmCounters must be between zero and 29")
  require(Set(0, 32, 64).contains(floatingPointBits), "floatingPointBits must be zero, 32 or 64")
  require(!(enableZcb || enableZcmop) || enableC, "Compressed extensions require C")
  require(!enableZawrs || enableA, "Zawrs requires A")
  require(!(enableZfa || enableZfhmin || enableZfh || enableZfbfmin) || floatingPointBits != 0, "Floating extensions require F")
  require(Set(128, 256, 512, 1024, 2048).contains(vectorVlen), "vectorVlen must be 128, 256, 512, 1024, or 2048")
  require(Set(64, 128, 256, 512, 1024, 2048).contains(vectorDlen), "vectorDlen must be 64, 128, 256, 512, 1024, or 2048")
  require(vectorDlen <= vectorVlen, "vectorDlen must not exceed vectorVlen")
  require(Set(1, 4, 8).contains(vectorQueueEntries), "vectorQueueEntries must be 1, 4, or 8")
  require(Set(64, 128, 256, 512).contains(vectorMemBits), "vectorMemBits must be 64, 128, 256, or 512")
  require(Set(1, 2).contains(vectorFmaPipes), "vectorFmaPipes must be 1 or 2")
  require(!enableVector || vectorMemBits <= vectorDlen, "vectorMemBits must not exceed vectorDlen")
  require(!enableZvfhmin || enableVector, "Zvfhmin requires V")
  require(!enableZvfh || enableVector, "Zvfh requires V")
  require(!enableZvfh || enableZfhmin || enableZfh, "Zvfh requires Zfhmin")
  require(!enableZvfbfmin || enableVector, "Zvfbfmin requires V")
  require(!enableZvfbfwma || enableVector, "Zvfbfwma requires V")
  require(!enableZvfbfwma || (enableZfbfmin && enableZvfbfmin), "Zvfbfwma requires Zfbfmin and Zvfbfmin")
  require(!enableZvbb || enableVector, "Zvbb requires V")
  require(issueWidth >= 1 && issueWidth <= 3, "issueWidth must be between 1 and 3")
  require(Set(0, 8, 16, 64, 128, 256, 512).contains(branchPredictorEntries), "branchPredictorEntries must be zero, 8, 16, 64, 128, 256 or 512")
  require(!enableSupervisorExternalInterrupt || enableSupervisorMode, "Supervisor external interrupt pin requires supervisor mode")
  require(!enableAclintSswi || (enableSupervisorMode && localInterruptBase.nonEmpty), "ACLINT SSWI requires supervisor mode and localInterruptBase")
  require(!asyncTimeTick || localInterruptBase.nonEmpty, "asyncTimeTick requires localInterruptBase")
  require(plicSources >= 1 && plicSources <= 1023, "plicSources must be between 1 and 1023")
  require(plicPriorityBits >= 1 && plicPriorityBits <= 8, "plicPriorityBits must be between 1 and 8")
  require(rnmiVector >= 0 && rnmiVector < (BigInt(1) << physicalAddressBits), "rnmiVector must fit the physical address space")
  require((rnmiVector & 1) == 0, "rnmiVector must be halfword aligned")
  require(reriRecords >= 0 && reriRecords <= 8, "reriRecords must be between zero and eight")
  memoryRegions.foreach(r => require(r.base + r.size <= (BigInt(1) << physicalAddressBits), "Memory region exceeds physical address space"))
  memoryRegions.sortBy(_.base).sliding(2).filter(_.size == 2).foreach { pair =>
    require(pair.head.base + pair.head.size <= pair.last.base, "Memory regions must not overlap")
  }

  def validateFrontend(): Unit =
    validateProtection()
    validatePrediction()
    require(!enableBurstRefill || iCacheBytes != 0, "Burst refill requires an instruction cache")
    require(!enableL1IPrefetch || (iCacheBytes != 0 && enableBurstRefill), "L1I prefetch requires an instruction cache with burst refill")
    require(iCacheBytes != 0 || iCacheWays == 1, "Instruction cache associativity requires an instruction cache")
    require((resetVector & (if enableC then 1 else 3)) == 0, "Frontend resetVector must satisfy IALIGN")
    require(!enableSmrnmi || (rnmiVector & (if enableC then 1 else 3)) == 0, "rnmiVector must satisfy IALIGN")

  def validateBackend(): Unit =
    require(asidBits == 0 || enableTranslation, "ASID requires paged translation")
    require(!enableSmrnmi || (rnmiVector & (if enableC then 1 else 3)) == 0, "rnmiVector must satisfy IALIGN")
    validateProtection()
    validatePrediction()
    validateCounters()
    validateVector()

  def validateVector(): Unit =
    if enableVector then
      require(floatingPointBits == 64, "V requires double-precision floating-point")
      require(vectorMemBits <= vectorDlen, "vectorMemBits must not exceed vectorDlen")

  def validateVectorUnit(): Unit =
    require(enableVector, "Vector unit requires enableVector")
    require(vectorMemBits <= vectorDlen, "vectorMemBits must not exceed vectorDlen")

  def validateCounters(): Unit =
    require(hpmCounters == 0 || (enableCounters && enableInterrupts), "HPM counters require counters and interrupts")
    require(!enableSstc || (enableCounters && enableSupervisorMode && enableInterrupts), "Sstc requires counters, supervisor mode and interrupts")

  def validatePrediction(): Unit =
    require(branchPredictorEntries == 0 || enableBranchPrediction, "Dynamic prediction requires branch prediction")

  def validateCore(): Unit =
    require(!hasTranslationCache || enableTranslation, "Translation cache requires paged translation")
    validateFrontend()
    validateBackend()

  def validateProtection(): Unit =
    require(!enableHypervisorMode || enableTranslation, "Hypervisor mode requires paged translation")
    require(!enableSvinval || enableSupervisorMode, "Svinval requires supervisor mode")
    require(!enableSvpbmt || enableTranslation, "Svpbmt requires paged translation")
    require(!enableSvnapot || enableTranslation, "Svnapot requires paged translation")
    require(!enableSsnpm || enableSupervisorMode, "Ssnpm requires supervisor mode")
    require(virtualAddressBits == 0 || enableSupervisorMode, "Paged translation requires supervisor mode")
    require(Set(0, 16, 32).contains(pmpEntries), "RTL supports zero, sixteen or thirty-two PMP entries")
    require(!enableSupervisorMode || (enableUserMode && enableInterrupts), "Supervisor mode requires user mode and interrupts")

  def validateRtl(): Unit =
    require(!enableJtag || (debugBase.nonEmpty && jtagIdcode.nonEmpty), "JTAG requires a debug window and explicit IDCODE")
    validateCore()
    validateFabric()
    validateDataCache()
    require(!enableDataBurstRefill || dCacheBytes != 0, "Data burst refill requires a data cache")
    validateSharedCache()
    def executableVector(address: BigInt): Boolean = memoryRegions.exists { r =>
      r.executable && !r.device && address >= r.base && address + (if enableC then 2 else 4) <= r.base + r.size
    }
    require(executableVector(resetVector), "Reset vector must be in executable memory")
    require(!enableSmrnmi || executableVector(rnmiVector), "RNMI vector must be in executable memory")

  def resolvedFabricReadSlots: Int = fabricReadSlots.getOrElse(
    if hartCount > 1 then 2
    else if dCacheWriteback && (loadQueueEntries > 1 || dCacheMshrs > 1) then math.min(8, math.max(loadQueueEntries, dCacheMshrs) + 1)
    else 0
  )

  def resolvedWritebackBufferEntries: Int = dCacheWritebackBufferEntries.getOrElse(
    if dCacheBytes != 0 && dCacheWriteback && enableDataBurstRefill && dCacheWriteAllocate && !clusterInterconnect then
      if dCacheMshrs >= 4 then 4 else 2
    else 0
  )

  def hasWritebackBuffer: Boolean = resolvedWritebackBufferEntries > 0

  def validateDataCache(): Unit =
    require(dCacheBytes != 0 || dCacheWays == 1, "Associativity requires a data cache")
    require(dCacheBytes != 0 || dCacheMshrs == 1, "Multiple MSHRs require a data cache")
    require(!dCacheWriteAllocate || (dCacheBytes != 0 && dCacheWriteback), "Write-allocate requires a writeback data cache")
    require(!enableL1DPrefetch || (dCacheBytes != 0 && dCacheWriteback && enableDataBurstRefill && dCacheMshrs >= 4),
      "L1D prefetch requires a writeback 64-byte line data cache with at least four MSHRs")
    require(dCacheWritebackBufferEntries.forall(_ == 0) || (dCacheBytes != 0 && dCacheWriteback && enableDataBurstRefill && !clusterInterconnect),
      "Writeback buffer requires a legacy 64-byte writeback data cache")

  def validateSharedCache(): Unit =
    if clusterInterconnect then
      require(dCacheBytes != 0 && dCacheWriteback, "Cluster interconnect requires a writeback data cache")
      require(!enableAxiWriteCombine, "AXI write combining is unsupported with clusterInterconnect")
      require(l2CacheBytes == 0 || Set(131072, 262144, 524288).contains(l2CacheBytes),
        "Cluster L2 supports zero, 131072, 262144, or 524288 bytes per cluster")
      require(l3CacheBytes == 0 || Set(524288, 1048576, 2097152, 4194304).contains(l3CacheBytes),
        "Cluster L3 supports zero, 524288, 1048576, 2097152, or 4194304 total bytes")
      require(!(clusterCount == 1 && l3CacheBytes != 0 && enableCoherentDmaPort && axiMemPorts > 1),
        "Single-cluster L3 with coherent DMA requires axiMemPorts == 1")
      val maxMemPorts = if clusterCount == 2 then 2 else 4
      require(axiMemPorts <= maxMemPorts,
        "axiMemPorts must divide the cluster bank or home-node count")
      require(dmaMaxOutstanding == 1 || enableCoherentDmaPort,
        "Multi-outstanding DMA requires enableCoherentDmaPort")
      if chiInterconnect then
        require(coherentDataBits == 256, "CHI interconnect requires coherentDataBits == 256")
        require(dCacheBytes != 0 && dCacheWriteback, "CHI interconnect requires a writeback data cache")
        require(axiMemPorts == 1, "CHI interconnect requires axiMemPorts == 1")
        require(l3CacheBytes == 0, "CHI interconnect does not support an HN-F L3 cache")
        require(!enableJtag, "CHI interconnect does not support JTAG debug memory sideband")
        if externalChiMode == "ExposeRnf" then
          require(clusterCount == 1, "ExposeRnf requires a single cluster (hartCount <= 4)")
          require(externalChiNodeId >= 0 && externalChiNodeId <= 3,
            "ExposeRnf externalChiNodeId must be in [0, 3]")
          require(localInterruptBase.isEmpty, "ExposeRnf requires localInterruptBase = None")
          require(!enableCoherentDmaPort, "ExposeRnf does not support an internal coherent DMA port")
          require(!enableSplitMmioAxi, "ExposeRnf does not support split MMIO AXI")
          require(!externalAxi5, "ExposeRnf exposes CHI-E RN-F rather than external AXI5")
        else if externalChiMode == "ExposeSnf" then
          require(localInterruptBase.isEmpty, "ExposeSnf requires localInterruptBase = None")
          require(!enableSplitMmioAxi, "ExposeSnf does not support split MMIO AXI")
          require(!externalAxi5, "ExposeSnf exposes CHI-E SN-F rather than external AXI5")
        else if externalChiMode == "ExposeCoherentPeer" then
          require(!enableChiSysco, "CHI SYSCOREQ/SYSCOACK is not supported with ExposeCoherentPeer")
          require(!externalChiPeerRnf || clusterCount <= 3,
            "ExposeCoherentPeer with externalChiPeerRnf requires clusterCount <= 3 (hartCount <= 12)")
      else
        require(externalChiMode == "None", "External CHI export requires chiInterconnect")
        require(!enableChiSysco, "CHI SYSCOREQ/SYSCOACK requires chiInterconnect")
        require(!externalAxi5, "External AXI5 mode requires chiInterconnect")
    else
      require(!chiInterconnect, "CHI interconnect requires clusterInterconnect")
      require(externalChiMode == "None", "External CHI export requires chiInterconnect")
      require(!enableChiSysco, "CHI SYSCOREQ/SYSCOACK requires chiInterconnect")
      require(!externalAxi5, "External AXI5 mode requires chiInterconnect")
      require(l2CacheBytes == 0 || l2CacheBytes == 131072, "RTL supports zero or 131072 shared cache bytes")
      require(l3CacheBytes == 0, "Sliced L3 requires clusterInterconnect")
      require(axiMemPorts == 1, "Multiple AXI memory ports require clusterInterconnect")
      require(axiWriteSlots == 1, "Multiple AXI write slots require clusterInterconnect")
      require(!enableCoherentDmaPort, "Coherent DMA port requires clusterInterconnect")
      require(dmaMaxOutstanding == 1, "Multi-outstanding DMA requires clusterInterconnect")
      require(!enableL2Prefetch, "L2 prefetch requires clusterInterconnect")

  def validateReadSlots(): Unit =
    require(resolvedFabricReadSlots >= (if hartCount == 1 then 0 else 1) &&
      resolvedFabricReadSlots <= (math.max(loadQueueEntries, dCacheMshrs) + 1) * hartCount,
      "Read slots must fit the instruction and data clients")

  def validateFabric(): Unit =
    validateReadSlots()
    require(!dCacheWriteback || dCacheBytes != 0, "Writeback requires a data cache")
    localInterruptBase.foreach { base =>
      require(enableInterrupts, "Local interrupt sources require machine interrupts")
      require(base >= 0 && (base & 65535) == 0 && base + 65536 <= (BigInt(1) << physicalAddressBits), "Local interrupt window must be aligned and fit the physical address space")
      require(memoryRegions.exists(r => r.device && r.readable && r.writable && !r.executable && !r.atomic &&
        r.base <= base && base + 65536 <= r.base + r.size), "Local interrupts require a readable writable device region")
    }

  def enableTranslation: Boolean = virtualAddressBits != 0 && enableSupervisorMode
  def blockMemoryRegions: Seq[MemoryRegion] =
    memoryRegions.sortBy(_.base).foldLeft(Vector.empty[MemoryRegion]) { (regions, region) =>
      regions.lastOption match
        case Some(previous) if previous.base + previous.size == region.base &&
          previous.copy(base = region.base, size = region.size) == region =>
          regions.dropRight(1) :+ previous.copy(size = previous.size + region.size)
        case _ => regions :+ region
    }
  def enableDebugMemory: Boolean = enableJtag && debugBase.nonEmpty
  def atomicTranslationEntries: Int = if enableTranslation && enableA && dTlbEntries == 0 then 1 else 0
  def preciseTranslationMaintenance: Boolean = hasTranslationCache && (asidBits != 0 || iTlbEntries != 0 || dTlbEntries != 0 || l2TlbEntries != 0 || pwcEntries != 0 || atomicTranslationEntries != 0)
  def hasTranslationCache: Boolean = tlbEntries != 0 || iTlbEntries != 0 || dTlbEntries != 0 || l2TlbEntries != 0 || pwcEntries != 0 || atomicTranslationEntries != 0
  def enableDataBurstRefill: Boolean = dCacheRefillBytes == 64
  def enableLineRefill: Boolean = enableBurstRefill || enableDataBurstRefill
  def enableEarlyLoad: Boolean = dCacheBytes != 0 && dCacheWays == 1 && loadQueueEntries == 2 && storeBufferEntries == 0 && dCacheMshrs == 1 && !enableHypervisorMode && !enableC && hartCount == 1 && !enableCoherentDmaPort && !clusterInterconnect
  def enableViptFast: Boolean = dCacheBytes != 0 && loadQueueEntries >= 2 && !enableEarlyLoad
  def hasScoreboardLmb: Boolean = loadQueueEntries > 2 && !enableTrace && !enableHwTrace && !enableEarlyLoad

  val xlen: Int = 64
  val vectorElen: Int = 64
  def vectorLanes: Int = if enableVector then vectorDlen / 64 else 0
  def vectorVlenBytes: Int = if enableVector then vectorVlen / 8 else 0
  def vectorDlenBytes: Int = if enableVector then vectorDlen / 8 else 0
  def vectorWordsPerRegPerLane: Int = if enableVector then vectorVlen / vectorDlen else 0
  def vectorLaneDepth: Int = if enableVector then 32 * vectorWordsPerRegPerLane else 0
  def vectorLaneAddrBits: Int = if enableVector then Integer.numberOfTrailingZeros(vectorLaneDepth) else 1
  def vectorVlBits: Int = if enableVector then Integer.numberOfTrailingZeros(vectorVlen) + 1 else 1
  def vectorVstartBits: Int = if enableVector then Integer.numberOfTrailingZeros(vectorVlen) else 1
  def vectorClusters: Int = if enableVector then math.max(1, vectorLanes / 4) else 0
  def vectorLanesPerCluster: Int = if enableVector then math.min(4, vectorLanes) else 0
  def vectorBeatBits: Int = if enableVector then math.max(1, Integer.numberOfTrailingZeros(math.max(2, vectorWordsPerRegPerLane))) else 1
  def vectorGroupBeatBits: Int = if enableVector then 3 + Integer.numberOfTrailingZeros(vectorWordsPerRegPerLane) else 1
  def vectorQueueIdBits: Int = if enableVector then math.max(1, Integer.numberOfTrailingZeros(math.max(2, vectorQueueEntries))) else 1
  def hasNativeVectorMemory: Boolean = enableVector && vectorMemBits > 64 && vectorMemBits <= axiDataBits
  def vectorCacheRows: Boolean = hasNativeVectorMemory &&
    vectorMemBits == 128 && dCacheBytes != 0 && dCacheWriteback &&
    enableDataBurstRefill && !clusterInterconnect && !enablePerHartReset
  def vectorReadBursts: Boolean = !clusterInterconnect && hasNativeVectorMemory && vectorMemBits == axiDataBits && (!dCacheWriteback || vectorMemBits == 512)
  def wideUncachedFetch: Boolean = !clusterInterconnect && iCacheBytes == 0 && hasNativeVectorMemory && !enableC && axiDataBits == 512
  def fabricRequesters: Int = hartCount * (if hasNativeVectorMemory then 3 else 2)
  def memoryPortBits: Int = if hasNativeVectorMemory then vectorMemBits else 64
  def vectorMemBytes: Int = if enableVector then vectorMemBits / 8 else 0
  def vectorVrfBytesPerHart: Int = if enableVector then 32 * vectorVlenBytes else 0
  def vectorVrfBanksPerLane: Int = if enableVector then 4 else 0
  val axiIdBits: Int = math.max(1, 32 - Integer.numberOfLeadingZeros(
    math.max(math.max(hartCount, resolvedFabricReadSlots), math.max(axiWriteSlots, dmaMaxOutstanding)) - 1))
  def axiParameter: AxiParameter = AxiParameter(physicalAddressBits, axiDataBits, axiIdBits)
  def isExternalChiRnf: Boolean = chiInterconnect && externalChiMode == "ExposeRnf"
  def isExternalChiPeer: Boolean = chiInterconnect && externalChiMode == "ExposeCoherentPeer"
  def isExternalChiSnf: Boolean = chiInterconnect && externalChiMode == "ExposeSnf"
  def hasExternalAxiPort: Boolean = !isExternalChiRnf && !isExternalChiSnf
  def effectiveAxi5Atomic: Boolean = externalAxi5 && axi5Atomic
  def effectiveAxi5Wakeup: Boolean = externalAxi5 && axi5Wakeup
  def effectiveAxi5Poison: Boolean = externalAxi5 && axi5Poison
  def externalChiPeerRnfNodeId: Int = clusterCount
  def externalChiPeerRniNodeId: Int = if enableCoherentDmaPort then 9 else 8
  def externalChiHnfNodeId: Int = 16
  def externalChiSnfNodeId: Int = 32
  def externalChiParameter: ChiEParameter = ChiEParameter(
    nodeIdBits = 7,
    txnIdBits = 12,
    addrBits = math.max(44, math.min(52, math.max(48, physicalAddressBits))),
    dataBits = 256,
    lCreditDepth = chiLCreditDepth,
    pipelineStages = chiPipelineStages,
    enableDct = true,
    enableDmt = true,
    reqRsvdcBits = 4,
    enableSysco = enableChiSysco,
    enableFormalLayers = false
  )
  def hartIdBits: Int = if enableBootStraps then 18 else 4
  def axi5Parameter: Axi5Parameter = Axi5Parameter(
    addressBits = physicalAddressBits,
    dataBits = axiDataBits,
    idBits = axiIdBits,
    regionBits = axiParameter.regionBits,
    userBits = axiParameter.userBits,
    atomicTransactions = effectiveAxi5Atomic,
    wakeup = effectiveAxi5Wakeup,
    poison = effectiveAxi5Poison
  )
  def clusterCount: Int = if !clusterInterconnect then 0 else (hartCount + 3) / 4
  def coherentLinkParameter: CoherentLinkParameter = CoherentLinkParameter(physicalAddressBits, coherentDataBits)
  def probeDataBits: Int = if clusterInterconnect then coherentDataBits else 64
  def axiInterleaveShift: Int = if clusterCount >= 2 then 8 else 6
  val registerCount: Int = 32
  val pipelineStages: Int = 8
  val cacheLineBytes: Int = 64
  val fetchWords: Int = if iCacheBytes == 0 then 1 else if issueWidth >= 2 then 4 else 1
  val fastFetchLocal: Boolean = fetchWords > 1 || (iCacheBytes != 0 && enableC)
  val fetchCountBits: Int = 32 - Integer.numberOfLeadingZeros(fetchWords)
  val wideUncachedWords: Int = if wideUncachedFetch && issueWidth >= 2 then 4 else 1
  val frontendFetchWords: Int = math.max(fetchWords, wideUncachedWords)
  val frontendFetchCountBits: Int = 32 - Integer.numberOfLeadingZeros(frontendFetchWords)
  val frontendMaxPackets: Int = if enableC && fetchWords > 1 then 2 * fetchWords else frontendFetchWords
  val frontendPacketCountBits: Int = 32 - Integer.numberOfLeadingZeros(frontendMaxPackets)
  val frontendCapacity: Int =
    if enableC && fetchWords > 1 then 16
    else if (iCacheBytes != 0 && !enableC) || wideUncachedWords > 1 then 2 * math.max(1, frontendMaxPackets - 1)
    else issueWidth
  val issueCountBits: Int = 32 - Integer.numberOfLeadingZeros(issueWidth)
  val backendCapacity: Int = (6 + loadQueueEntries) * issueWidth
  val pipelineOccupancyBits: Int = 32 - Integer.numberOfLeadingZeros(backendCapacity)
  val maxInflight: Int = backendCapacity + frontendCapacity
  val productName: String = "DitDah-A1"

given upickle.default.ReadWriter[DitDahA1Parameter] =
  import DitDahA1Config.readBigInt
  import upickle.default.{read, writeJs}
  def readOpt[T: upickle.default.Reader](v: ujson.Value): Option[T] =
    if v.isNull then None else Some(read[T](v))
  def readOptBigInt(v: ujson.Value): Option[BigInt] =
    if v.isNull then None else Some(readBigInt(v))
  def writeOpt[T: upickle.default.Writer](v: Option[T]): ujson.Value =
    v.map(writeJs(_)).getOrElse(ujson.Null)
  def writeOptBigInt(v: Option[BigInt]): ujson.Value =
    v.map(x => ujson.Str(x.toString)).getOrElse(ujson.Null)

  upickle.default.readwriter[ujson.Value].bimap[DitDahA1Parameter](
    p => ujson.Obj(
      "resetVector" -> ujson.Str(p.resetVector.toString),
      "hartCount" -> writeJs(p.hartCount),
      "fabricReadSlots" -> writeOpt(p.fabricReadSlots),
      "physicalAddressBits" -> writeJs(p.physicalAddressBits),
      "virtualAddressBits" -> writeJs(p.virtualAddressBits),
      "tlbEntries" -> writeJs(p.tlbEntries),
      "iTlbEntries" -> writeJs(p.iTlbEntries),
      "dTlbEntries" -> writeJs(p.dTlbEntries),
      "l2TlbEntries" -> writeJs(p.l2TlbEntries),
      "pwcEntries" -> writeJs(p.pwcEntries),
      "asidBits" -> writeJs(p.asidBits),
      "iCacheBytes" -> writeJs(p.iCacheBytes),
      "iCacheWays" -> writeJs(p.iCacheWays),
      "dCacheBytes" -> writeJs(p.dCacheBytes),
      "dCacheWays" -> writeJs(p.dCacheWays),
      "dCacheRefillBytes" -> writeJs(p.dCacheRefillBytes),
      "dCacheWriteback" -> writeJs(p.dCacheWriteback),
      "dCacheWriteAllocate" -> writeJs(p.dCacheWriteAllocate),
      "dCacheWritebackBufferEntries" -> writeOpt(p.dCacheWritebackBufferEntries),
      "dCacheMshrs" -> writeJs(p.dCacheMshrs),
      "storeBufferEntries" -> writeJs(p.storeBufferEntries),
      "l2CacheBytes" -> writeJs(p.l2CacheBytes),
      "l3CacheBytes" -> writeJs(p.l3CacheBytes),
      "clusterInterconnect" -> writeJs(p.clusterInterconnect),
      "chiInterconnect" -> writeJs(p.chiInterconnect),
      "chiTopology" -> writeJs(p.chiTopology),
      "chiPipelineStages" -> writeJs(p.chiPipelineStages),
      "chiLCreditDepth" -> writeJs(p.chiLCreditDepth),
      "externalChiMode" -> writeJs(p.externalChiMode),
      "externalChiPeerRnf" -> writeJs(p.externalChiPeerRnf),
      "externalChiPeerRni" -> writeJs(p.externalChiPeerRni),
      "externalChiNodeId" -> writeJs(p.externalChiNodeId),
      "enableChiSysco" -> writeJs(p.enableChiSysco),
      "axiNonSecure" -> writeJs(p.axiNonSecure),
      "externalAxi5" -> writeJs(p.externalAxi5),
      "axi5Atomic" -> writeJs(p.axi5Atomic),
      "axi5Wakeup" -> writeJs(p.axi5Wakeup),
      "axi5Poison" -> writeJs(p.axi5Poison),
      "coherentDataBits" -> writeJs(p.coherentDataBits),
      "axiDataBits" -> writeJs(p.axiDataBits),
      "enableSplitMmioAxi" -> writeJs(p.enableSplitMmioAxi),
      "enableAxiWriteCombine" -> writeJs(p.enableAxiWriteCombine),
      "axiMemPorts" -> writeJs(p.axiMemPorts),
      "axiWriteSlots" -> writeJs(p.axiWriteSlots),
      "enableCoherentDmaPort" -> writeJs(p.enableCoherentDmaPort),
      "dmaMaxOutstanding" -> writeJs(p.dmaMaxOutstanding),
      "enableL1IPrefetch" -> writeJs(p.enableL1IPrefetch),
      "enableL1DPrefetch" -> writeJs(p.enableL1DPrefetch),
      "enableL2Prefetch" -> writeJs(p.enableL2Prefetch),
      "pmpEntries" -> writeJs(p.pmpEntries),
      "issueWidth" -> writeJs(p.issueWidth),
      "loadQueueEntries" -> writeJs(p.loadQueueEntries),
      "enableM" -> writeJs(p.enableM),
      "enableA" -> writeJs(p.enableA),
      "enableZawrs" -> writeJs(p.enableZawrs),
      "enableZicboz" -> writeJs(p.enableZicboz),
      "enableZicbom" -> writeJs(p.enableZicbom),
      "enableMisaligned" -> writeJs(p.enableMisaligned),
      "enableC" -> writeJs(p.enableC),
      "floatingPointBits" -> writeJs(p.floatingPointBits),
      "enableZba" -> writeJs(p.enableZba),
      "enableZbb" -> writeJs(p.enableZbb),
      "enableZbc" -> writeJs(p.enableZbc),
      "enableZbs" -> writeJs(p.enableZbs),
      "enableZicond" -> writeJs(p.enableZicond),
      "enableZimop" -> writeJs(p.enableZimop),
      "enableZcb" -> writeJs(p.enableZcb),
      "enableZcmop" -> writeJs(p.enableZcmop),
      "enableZfa" -> writeJs(p.enableZfa),
      "enableZfhmin" -> writeJs(p.enableZfhmin),
      "enableZfh" -> writeJs(p.enableZfh),
      "enableZfbfmin" -> writeJs(p.enableZfbfmin),
      "enableVector" -> writeJs(p.enableVector),
      "vectorVlen" -> writeJs(p.vectorVlen),
      "vectorDlen" -> writeJs(p.vectorDlen),
      "vectorQueueEntries" -> writeJs(p.vectorQueueEntries),
      "vectorMemBits" -> writeJs(p.vectorMemBits),
      "vectorFmaPipes" -> writeJs(p.vectorFmaPipes),
      "enableZvfhmin" -> writeJs(p.enableZvfhmin),
      "enableZvfh" -> writeJs(p.enableZvfh),
      "enableZvfbfmin" -> writeJs(p.enableZvfbfmin),
      "enableZvfbfwma" -> writeJs(p.enableZvfbfwma),
      "enableZvbb" -> writeJs(p.enableZvbb),
      "enableCounters" -> writeJs(p.enableCounters),
      "hpmCounters" -> writeJs(p.hpmCounters),
      "enableSstc" -> writeJs(p.enableSstc),
      "enableInterrupts" -> writeJs(p.enableInterrupts),
      "enableUserMode" -> writeJs(p.enableUserMode),
      "enableSupervisorMode" -> writeJs(p.enableSupervisorMode),
      "enableHypervisorMode" -> writeJs(p.enableHypervisorMode),
      "enableSvinval" -> writeJs(p.enableSvinval),
      "enableSvpbmt" -> writeJs(p.enableSvpbmt),
      "enableSvnapot" -> writeJs(p.enableSvnapot),
      "enableSsnpm" -> writeJs(p.enableSsnpm),
      "enableBurstRefill" -> writeJs(p.enableBurstRefill),
      "enableBranchPrediction" -> writeJs(p.enableBranchPrediction),
      "branchPredictorEntries" -> writeJs(p.branchPredictorEntries),
      "enableTrace" -> writeJs(p.enableTrace),
      "enableFormalLayers" -> writeJs(p.enableFormalLayers),
      "enableJtag" -> writeJs(p.enableJtag),
      "triggerCount" -> writeJs(p.triggerCount),
      "enableDebugSba" -> writeJs(p.enableDebugSba),
      "enableHwTrace" -> writeJs(p.enableHwTrace),
      "jtagIdcode" -> writeOpt(p.jtagIdcode),
      "debugBase" -> writeOptBigInt(p.debugBase),
      "localInterruptBase" -> writeOptBigInt(p.localInterruptBase),
      "enableSupervisorExternalInterrupt" -> writeJs(p.enableSupervisorExternalInterrupt),
      "enableAclintSswi" -> writeJs(p.enableAclintSswi),
      "asyncTimeTick" -> writeJs(p.asyncTimeTick),
      "enableExternalResetVector" -> writeJs(p.enableExternalResetVector),
      "enableHartStatusPins" -> writeJs(p.enableHartStatusPins),
      "enableSmrnmi" -> writeJs(p.enableSmrnmi),
      "rnmiVector" -> ujson.Str(p.rnmiVector.toString),
      "enableCacheEcc" -> writeJs(p.enableCacheEcc),
      "reriRecords" -> writeJs(p.reriRecords),
      "enablePowerControl" -> writeJs(p.enablePowerControl),
      "enableAlwaysOnClock" -> writeJs(p.enableAlwaysOnClock),
      "enableBootStraps" -> writeJs(p.enableBootStraps),
      "enableCoreStatus" -> writeJs(p.enableCoreStatus),
      "enablePerHartReset" -> writeJs(p.enablePerHartReset),
      "enableDft" -> writeJs(p.enableDft),
      "plicSources" -> writeJs(p.plicSources),
      "plicPriorityBits" -> writeJs(p.plicPriorityBits),
      "memoryRegions" -> writeJs(p.memoryRegions)
    ),
    v =>
      val o = v.obj
      val d = DitDahA1Parameter()
      def get[T: upickle.default.Reader](k: String, default: T): T = o.get(k).map(read[T](_)).getOrElse(default)
      DitDahA1Parameter(
        resetVector = o.get("resetVector").map(readBigInt).getOrElse(d.resetVector),
        hartCount = get("hartCount", d.hartCount),
        fabricReadSlots = o.get("fabricReadSlots").map(readOpt[Int]).getOrElse(d.fabricReadSlots),
        physicalAddressBits = get("physicalAddressBits", d.physicalAddressBits),
        virtualAddressBits = get("virtualAddressBits", d.virtualAddressBits),
        tlbEntries = get("tlbEntries", d.tlbEntries),
        iTlbEntries = get("iTlbEntries", d.iTlbEntries),
        dTlbEntries = get("dTlbEntries", d.dTlbEntries),
        l2TlbEntries = get("l2TlbEntries", d.l2TlbEntries),
        pwcEntries = get("pwcEntries", d.pwcEntries),
        asidBits = get("asidBits", d.asidBits),
        iCacheBytes = get("iCacheBytes", d.iCacheBytes),
        iCacheWays = get("iCacheWays", d.iCacheWays),
        dCacheBytes = get("dCacheBytes", d.dCacheBytes),
        dCacheWays = get("dCacheWays", d.dCacheWays),
        dCacheRefillBytes = get("dCacheRefillBytes", d.dCacheRefillBytes),
        dCacheWriteback = get("dCacheWriteback", d.dCacheWriteback),
        dCacheWriteAllocate = get("dCacheWriteAllocate", d.dCacheWriteAllocate),
        dCacheWritebackBufferEntries = o.get("dCacheWritebackBufferEntries").map(readOpt[Int]).getOrElse(d.dCacheWritebackBufferEntries),
        dCacheMshrs = get("dCacheMshrs", d.dCacheMshrs),
        storeBufferEntries = get("storeBufferEntries", d.storeBufferEntries),
        l2CacheBytes = get("l2CacheBytes", d.l2CacheBytes),
        l3CacheBytes = get("l3CacheBytes", d.l3CacheBytes),
        clusterInterconnect = get("clusterInterconnect", d.clusterInterconnect),
        chiInterconnect = get("chiInterconnect", d.chiInterconnect),
        chiTopology = get("chiTopology", d.chiTopology),
        chiPipelineStages = get("chiPipelineStages", d.chiPipelineStages),
        chiLCreditDepth = get("chiLCreditDepth", d.chiLCreditDepth),
        externalChiMode = get("externalChiMode", d.externalChiMode),
        externalChiPeerRnf = get("externalChiPeerRnf", d.externalChiPeerRnf),
        externalChiPeerRni = get("externalChiPeerRni", d.externalChiPeerRni),
        externalChiNodeId = get("externalChiNodeId", d.externalChiNodeId),
        enableChiSysco = get("enableChiSysco", d.enableChiSysco),
        axiNonSecure = get("axiNonSecure", d.axiNonSecure),
        externalAxi5 = get("externalAxi5", d.externalAxi5),
        axi5Atomic = get("axi5Atomic", d.axi5Atomic),
        axi5Wakeup = get("axi5Wakeup", d.axi5Wakeup),
        axi5Poison = get("axi5Poison", d.axi5Poison),
        coherentDataBits = get("coherentDataBits", d.coherentDataBits),
        axiDataBits = get("axiDataBits", d.axiDataBits),
        enableSplitMmioAxi = get("enableSplitMmioAxi", d.enableSplitMmioAxi),
        enableAxiWriteCombine = get("enableAxiWriteCombine", d.enableAxiWriteCombine),
        axiMemPorts = get("axiMemPorts", d.axiMemPorts),
        axiWriteSlots = get("axiWriteSlots", d.axiWriteSlots),
        enableCoherentDmaPort = get("enableCoherentDmaPort", d.enableCoherentDmaPort),
        dmaMaxOutstanding = get("dmaMaxOutstanding", d.dmaMaxOutstanding),
        enableL1IPrefetch = get("enableL1IPrefetch", d.enableL1IPrefetch),
        enableL1DPrefetch = get("enableL1DPrefetch", d.enableL1DPrefetch),
        enableL2Prefetch = get("enableL2Prefetch", d.enableL2Prefetch),
        pmpEntries = get("pmpEntries", d.pmpEntries),
        issueWidth = get("issueWidth", d.issueWidth),
        loadQueueEntries = get("loadQueueEntries", d.loadQueueEntries),
        enableM = get("enableM", d.enableM),
        enableA = get("enableA", d.enableA),
        enableZawrs = get("enableZawrs", d.enableZawrs),
        enableZicboz = get("enableZicboz", d.enableZicboz),
        enableZicbom = get("enableZicbom", d.enableZicbom),
        enableMisaligned = get("enableMisaligned", d.enableMisaligned),
        enableC = get("enableC", d.enableC),
        floatingPointBits = get("floatingPointBits", d.floatingPointBits),
        enableZba = get("enableZba", d.enableZba),
        enableZbb = get("enableZbb", d.enableZbb),
        enableZbc = get("enableZbc", d.enableZbc),
        enableZbs = get("enableZbs", d.enableZbs),
        enableZicond = get("enableZicond", d.enableZicond),
        enableZimop = get("enableZimop", d.enableZimop),
        enableZcb = get("enableZcb", d.enableZcb),
        enableZcmop = get("enableZcmop", d.enableZcmop),
        enableZfa = get("enableZfa", d.enableZfa),
        enableZfhmin = get("enableZfhmin", d.enableZfhmin),
        enableZfh = get("enableZfh", d.enableZfh),
        enableZfbfmin = get("enableZfbfmin", d.enableZfbfmin),
        enableVector = get("enableVector", d.enableVector),
        vectorVlen = get("vectorVlen", d.vectorVlen),
        vectorDlen = get("vectorDlen", d.vectorDlen),
        vectorQueueEntries = get("vectorQueueEntries", d.vectorQueueEntries),
        vectorMemBits = get("vectorMemBits", d.vectorMemBits),
        vectorFmaPipes = get("vectorFmaPipes", d.vectorFmaPipes),
        enableZvfhmin = get("enableZvfhmin", d.enableZvfhmin),
        enableZvfh = get("enableZvfh", d.enableZvfh),
        enableZvfbfmin = get("enableZvfbfmin", d.enableZvfbfmin),
        enableZvfbfwma = get("enableZvfbfwma", d.enableZvfbfwma),
        enableZvbb = get("enableZvbb", d.enableZvbb),
        enableCounters = get("enableCounters", d.enableCounters),
        hpmCounters = get("hpmCounters", d.hpmCounters),
        enableSstc = get("enableSstc", d.enableSstc),
        enableInterrupts = get("enableInterrupts", d.enableInterrupts),
        enableUserMode = get("enableUserMode", d.enableUserMode),
        enableSupervisorMode = get("enableSupervisorMode", d.enableSupervisorMode),
        enableHypervisorMode = get("enableHypervisorMode", d.enableHypervisorMode),
        enableSvinval = get("enableSvinval", d.enableSvinval),
        enableSvpbmt = get("enableSvpbmt", d.enableSvpbmt),
        enableSvnapot = get("enableSvnapot", d.enableSvnapot),
        enableSsnpm = get("enableSsnpm", d.enableSsnpm),
        enableBurstRefill = get("enableBurstRefill", d.enableBurstRefill),
        enableBranchPrediction = get("enableBranchPrediction", d.enableBranchPrediction),
        branchPredictorEntries = get("branchPredictorEntries", d.branchPredictorEntries),
        enableTrace = get("enableTrace", d.enableTrace),
        enableFormalLayers = get("enableFormalLayers", d.enableFormalLayers),
        enableJtag = get("enableJtag", d.enableJtag),
        triggerCount = get("triggerCount", d.triggerCount),
        enableDebugSba = get("enableDebugSba", d.enableDebugSba),
        enableHwTrace = get("enableHwTrace", d.enableHwTrace),
        jtagIdcode = o.get("jtagIdcode").map(readOpt[Long]).getOrElse(d.jtagIdcode),
        debugBase = o.get("debugBase").map(readOptBigInt).getOrElse(d.debugBase),
        localInterruptBase = o.get("localInterruptBase").map(readOptBigInt).getOrElse(d.localInterruptBase),
        enableSupervisorExternalInterrupt = get("enableSupervisorExternalInterrupt", d.enableSupervisorExternalInterrupt),
        enableAclintSswi = get("enableAclintSswi", d.enableAclintSswi),
        asyncTimeTick = get("asyncTimeTick", d.asyncTimeTick),
        enableExternalResetVector = get("enableExternalResetVector", d.enableExternalResetVector),
        enableHartStatusPins = get("enableHartStatusPins", d.enableHartStatusPins),
        enableSmrnmi = get("enableSmrnmi", d.enableSmrnmi),
        rnmiVector = o.get("rnmiVector").map(readBigInt).getOrElse(d.rnmiVector),
        enableCacheEcc = get("enableCacheEcc", d.enableCacheEcc),
        reriRecords = get("reriRecords", d.reriRecords),
        enablePowerControl = get("enablePowerControl", d.enablePowerControl),
        enableAlwaysOnClock = get("enableAlwaysOnClock", d.enableAlwaysOnClock),
        enableBootStraps = get("enableBootStraps", d.enableBootStraps),
        enableCoreStatus = get("enableCoreStatus", d.enableCoreStatus),
        enablePerHartReset = get("enablePerHartReset", d.enablePerHartReset),
        enableDft = get("enableDft", d.enableDft),
        plicSources = get("plicSources", d.plicSources),
        plicPriorityBits = get("plicPriorityBits", d.plicPriorityBits),
        memoryRegions = get("memoryRegions", d.memoryRegions)
      )
  )

object DitDahA1Parameter:
  def uncached: DitDahA1Parameter = DitDahA1Parameter(
    virtualAddressBits = 0, iCacheBytes = 0, dCacheBytes = 0,
    l2CacheBytes = 0, pmpEntries = 0
  )
