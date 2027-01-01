// SPDX-FileCopyrightText: 2026 Huang Rui <vowstar@gmail.com>
// SPDX-License-Identifier: MIT
package com.vowstar.ditdah.a1

object DitDahA1ParameterCheck:
  private def rejects(body: => Unit): Unit =
    var rejected = false
    try body
    catch case _: IllegalArgumentException => rejected = true
    assert(rejected, "Invalid configuration was accepted")

  def run(): Unit =
    val baseline = DitDahA1Parameter()
    val supervisorMemory = DitDahA1Parameter.uncached.copy(enableSupervisorMode = true, enableUserMode = true, enableInterrupts = true)
    supervisorMemory.copy(enableSvinval = true).validateRtl()
    rejects { DitDahA1Parameter.uncached.copy(enableSvinval = true).validateCore() }
    for enabled <- Seq(false, true) do
      val selected = supervisorMemory.copy(enableSvinval = enabled)
      assert(DitDahA1Config.parameter(DitDahA1Config.document(selected)) == selected)
      assert(DitDahA1Config.document(selected)("implementation")("extensions").arr.exists(_.str == "Svinval") == enabled)
    supervisorMemory.copy(enableSsnpm = true).validateRtl()
    rejects { DitDahA1Parameter.uncached.copy(enableSsnpm = true).validateCore() }
    for mask <- 0 until 8 do
      val selected = supervisorMemory.copy(virtualAddressBits = 39, enableSvnapot = (mask & 1) != 0,
        enableSvpbmt = (mask & 2) != 0, enableSsnpm = (mask & 4) != 0)
      selected.validateRtl()
      assert(DitDahA1Config.parameter(DitDahA1Config.document(selected)) == selected)
    rejects { supervisorMemory.copy(enableSvnapot = true).validateCore() }
    rejects { supervisorMemory.copy(enableSvpbmt = true).validateCore() }
    assert(DitDahA1Config.document(baseline)("implementation")("extensions").arr.exists(_.str == "Zkt"))
    val debugWindow = DitDahA1Parameter.uncached.copy(debugBase = Some(65536))
    assert(DitDahA1Config.parameter(DitDahA1Config.document(debugWindow)) == debugWindow)
    debugWindow.copy(enableJtag = true, jtagIdcode = Some(1L)).validateRtl()
    rejects { debugWindow.copy(enableJtag = true).validateRtl() }
    for base <- Seq(BigInt(-4096), BigInt(1), BigInt(0), BigInt(1) << 56) do
      rejects { baseline.copy(debugBase = Some(base)); () }
    for id <- Seq(1L, 0x12345679L, 0xffffffffL) do
      val selected = baseline.copy(jtagIdcode = Some(id))
      assert(DitDahA1Config.parameter(DitDahA1Config.document(selected)) == selected)
    for id <- Seq(-1L, 0L, 2L, 0x100000001L) do
      rejects { baseline.copy(jtagIdcode = Some(id)); () }
    val firstBlockHalf = MemoryRegion(size = 32, executable = false)
    val secondBlockHalf = firstBlockHalf.copy(base = 32)
    assert(baseline.copy(memoryRegions = Seq(secondBlockHalf, firstBlockHalf)).blockMemoryRegions == Seq(firstBlockHalf.copy(size = 64)))
    for second <- Seq(secondBlockHalf.copy(writable = false), secondBlockHalf.copy(dataCacheable = true), secondBlockHalf.copy(base = 40)) do
      assert(baseline.copy(memoryRegions = Seq(firstBlockHalf, second)).blockMemoryRegions.size == 2)
    for enabled <- Seq(false, true) do
      val selected = DitDahA1Parameter.uncached.copy(enableJtag = enabled)
      selected.validateCore()
      assert(DitDahA1Config.parameter(DitDahA1Config.document(selected)) == selected)
      assert(DitDahA1Config.document(selected)("implementation")("instructions").arr.exists(_.str == "dret") == enabled)
      if enabled then rejects { selected.validateRtl() }
    val scalar = DitDahA1Parameter.uncached.copy(enableC = true, floatingPointBits = 64)
    for (selected, name, instruction) <- Seq(
      (scalar.copy(enableZicond = true), "Zicond", "czero.eqz"),
      (scalar.copy(enableZimop = true), "Zimop", "mop.rr.7"),
      (scalar.copy(enableZcb = true), "Zcb", "c.mul"),
      (scalar.copy(enableZcmop = true), "Zcmop", "c.mop.15"),
      (scalar.copy(enableZfa = true), "Zfa", "fcvtmod.w.d"),
      (scalar.copy(enableZfhmin = true), "Zfhmin", "fcvt.h.d"),
      (scalar.copy(enableZfh = true), "Zfh", "fmadd.h"),
      (scalar.copy(enableZfbfmin = true), "Zfbfmin", "fcvt.bf16.s"),
      (scalar.copy(enableZbc = true), "Zbc", "clmulh"),
      (scalar.copy(enableZfa = true, enableZfh = true), "Zfa", "fli.h")) do
      assert(DitDahA1Config.parameter(DitDahA1Config.document(selected)) == selected)
      assert(DitDahA1Config.document(selected)("implementation")("extensions").arr.exists(_.str == name))
      assert(DitDahA1Isa.instructions(selected).contains(instruction))
    assert(!DitDahA1Isa.instructions(scalar.copy(enableZfa = true)).contains("fli.h"))
    assert(!DitDahA1Isa.instructions(scalar.copy(enableZfhmin = true)).contains("fli.h"))
    assert(!DitDahA1Isa.instructions(scalar.copy(enableZfa = true, enableZfhmin = true)).contains("fli.h"))
    rejects { baseline.copy(enableZcb = true); () }
    rejects { baseline.copy(enableZcmop = true); () }
    rejects { baseline.copy(enableZfa = true); () }
    rejects { baseline.copy(enableZfhmin = true); () }
    rejects { baseline.copy(enableZfh = true); () }
    rejects { baseline.copy(enableZfbfmin = true); () }
    for enabled <- Seq(false, true) do
      val selected = baseline.copy(enableM = enabled)
      assert(DitDahA1Config.parameter(DitDahA1Config.document(selected)) == selected)
      assert(DitDahA1Isa.mulDivInstructions.forall(name => DitDahA1Isa.instructions(selected).contains(name) == enabled))
    for enabled <- Seq(false, true) do
      val selected = baseline.copy(enableA = enabled)
      assert(DitDahA1Config.parameter(DitDahA1Config.document(selected)) == selected)
      assert(DitDahA1Isa.atomicInstructions.forall(name => DitDahA1Isa.instructions(selected).contains(name) == enabled))
    for enabled <- Seq(false, true); width <- 1 to 3 do
      val selected = baseline.copy(enableC = enabled, issueWidth = width)
      assert(DitDahA1Config.parameter(DitDahA1Config.document(selected)) == selected)
      assert(DitDahA1Isa.compressedInstructions.forall(name => DitDahA1Isa.instructions(selected).contains(name) == enabled))
      assert(!enabled || selected.fetchWords == (if selected.iCacheBytes != 0 && width >= 2 then 4 else 1) && selected.frontendCapacity >= width)
      if enabled then selected.copy(resetVector = 2, virtualAddressBits = 0).validateFrontend()
    for mask <- 0 until 8 do
      val selected = baseline.copy(enableZba = (mask & 1) != 0, enableZbb = (mask & 2) != 0, enableZbs = (mask & 4) != 0)
      assert(DitDahA1Config.parameter(DitDahA1Config.document(selected)) == selected)
      assert(DitDahA1BitManip.encodings(selected).size == (if selected.enableZba then 8 else 0) + (if selected.enableZbb then 24 else 0) + (if selected.enableZbs then 8 else 0))
    for bits <- Seq(0, 32, 64) do
      val selected = baseline.copy(floatingPointBits = bits)
      assert(DitDahA1Config.parameter(DitDahA1Config.document(selected)) == selected)
      assert(DitDahA1Isa.floatingInstructions(bits).size == (if bits == 0 then 0 else if bits == 32 then 30 else 62))
    rejects { baseline.copy(floatingPointBits = 16); () }
    rejects { baseline.copy(floatingPointBits = 128); () }
    val highAddress = baseline.copy(resetVector = (BigInt(1) << 40) + 2)
    val encoded = upickle.default.write(highAddress)
    assert(upickle.default.read[DitDahA1Parameter](encoded) == highAddress)
    assert(DitDahA1Config.parameter(ujson.read(encoded)) == highAddress)
    assert(DitDahA1Config.parameter(DitDahA1Config.document(highAddress)) == highAddress)
    assert(DitDahA1Config.document(highAddress)("target")("xlen").num == 64)
    for count <- 1 to 16 do
      val selected = baseline.copy(hartCount = count)
      assert(DitDahA1Config.parameter(DitDahA1Config.document(selected)) == selected)
      assert(selected.axiIdBits == (if count <= 2 then 1 else if count <= 4 then 2 else if count <= 8 then 3 else 4))
      assert(DitDahA1Config.document(selected)("implementation")("fabricReadSlots").num == (if count == 1 then 0 else 2))
    assert(DitDahA1Config.document(baseline)("target")("maxHartCount").num == 16)
    assert(!DitDahA1Config.document(baseline.copy(pmpEntries = 64))("implementation").obj.contains("pmpEntries"))
    assert(DitDahA1Config.document(baseline)("target")("isa").str == "RV64GCB")
    assert(baseline.copy(l2CacheBytes = 0).l2CacheBytes == 0)
    assert(baseline.virtualAddressBits == 48)
    rejects { baseline.copy(resetVector = -1); () }
    rejects { baseline.copy(resetVector = 1); () }
    rejects { baseline.copy(resetVector = BigInt(1) << 56); () }
    rejects { baseline.copy(virtualAddressBits = 32); () }
    rejects { baseline.copy(hartCount = 0); () }
    rejects { baseline.copy(hartCount = 17); () }
    rejects { baseline.copy(iCacheBytes = 12288); () }
    rejects { baseline.copy(l2CacheBytes = 65536); () }
    rejects { baseline.copy(axiDataBits = 96); () }
    rejects { baseline.copy(pmpEntries = 65); () }
    rejects { DitDahA1Config.parameter(ujson.Obj("unused" -> 1)); () }
    val rtl = DitDahA1Parameter.uncached
    for address <- Seq(32, 56); data <- Seq(64, 128, 256, 512); count <- 1 to 16; slots <- 0 to 4 do
      val selected = rtl.copy(physicalAddressBits = address, axiDataBits = data, hartCount = count, fabricReadSlots = Some(slots))
      val ids = math.max(1, BigInt(math.max(count, slots) - 1).bitLength)
      assert(selected.axiParameter == AxiParameter(address, data, ids))
      assert(!upickle.default.writeJs(selected).obj.contains("axiParameter"))
    for (depth, width, bits) <- Seq((64, 8, 6), (128, 19, 7), (512, 32, 9), (1024, 64, 10), (16384, 64, 14)) do
      assert(StorageArray.addressBits(depth, width) == bits)
    for (depth, width) <- Seq((0, 64), (1, 64), (-2, 64), (96, 64), (64, 0), (64, -1)) do
      rejects { StorageArray.addressBits(depth, width); () }
    for enabled <- Seq(false, true); count <- Seq(0, 1, 2, 29); supervisor <- Seq(false, true); timer <- Seq(false, true) if !timer || (enabled && supervisor) do
      val selected = rtl.copy(enableCounters = enabled, hpmCounters = count, enableInterrupts = true,
        enableUserMode = supervisor, enableSupervisorMode = supervisor, enableSstc = timer)
      if !enabled && count != 0 then rejects { selected.validateBackend() }
      else
        selected.validateBackend()
        assert(DitDahA1Config.parameter(upickle.default.writeJs(selected)) == selected)
        assert(DitDahA1Config.parameter(DitDahA1Config.document(selected)) == selected)
        val extensions = DitDahA1Config.document(selected)("implementation")("extensions").arr.map(_.str).toSet
        for (name, present) <- Seq("Zicntr" -> enabled, "Zihpm" -> enabled, "Sscounterenw" -> (enabled && supervisor),
          "Sscofpmf" -> (enabled && count > 0), "Sstc" -> selected.enableSstc) do assert(extensions.contains(name) == present)
    for selected <- Seq(rtl.copy(hpmCounters = 1), rtl.copy(enableSstc = true)) do
      selected.validateFrontend(); selected.validateFabric()
      rejects { selected.validateBackend() }
    rejects { rtl.copy(enableCounters = true, hpmCounters = 1).validateCounters() }
    rejects { rtl.copy(enableSstc = true, enableSupervisorMode = true, enableInterrupts = true).validateCounters() }
    rejects { rtl.copy(enableCounters = true, enableSstc = true, enableInterrupts = true).validateCounters() }
    rejects { rtl.copy(enableCounters = true, enableSstc = true, enableSupervisorMode = true).validateCounters() }
    for count <- Seq(-1, 30) do rejects { rtl.copy(hpmCounters = count); () }
    for count <- Seq(1, 2, 3, 4, 16); slots <- 1 to 4 do
      val selected = rtl.copy(hartCount = count, fabricReadSlots = Some(slots))
      assert(DitDahA1Config.parameter(DitDahA1Config.document(selected)) == selected)
      assert(DitDahA1Config.document(selected)("implementation")("fabricReadSlots").num == slots)
      assert(selected.axiIdBits == math.max(1, 32 - Integer.numberOfLeadingZeros(math.max(count, slots) - 1)))
      if slots <= 2 * count then selected.validateFabric() else rejects { selected.validateFabric() }
    assert(DitDahA1Config.parameter(ujson.Obj("hartCount" -> 4, "fabricReadSlots" -> 3)).fabricReadSlots.contains(3))
    assert(DitDahA1Config.parameter(ujson.Obj("hartCount" -> 4, "fabricReadSlots" -> ujson.Null)).resolvedFabricReadSlots == 2)
    rtl.copy(fabricReadSlots = Some(0)).validateFabric()
    rejects { rtl.copy(fabricReadSlots = Some(-1)); () }
    rejects { rtl.copy(fabricReadSlots = Some(9)); () }
    rtl.copy(fabricReadSlots = Some(1)).validateFabric()
    rtl.copy(fabricReadSlots = Some(2)).validateFabric()
    rejects { rtl.copy(fabricReadSlots = Some(3)).validateFabric() }
    for enabled <- Seq(false, true) do
      val selected = rtl.copy(enableZawrs = enabled)
      selected.validateRtl()
      assert(DitDahA1Config.parameter(DitDahA1Config.document(selected)) == selected)
      assert(DitDahA1Isa.instructions(selected).contains("wrs.nto") == enabled)
    rejects { rtl.copy(enableA = false, enableZawrs = true); () }
    for enabled <- Seq(false, true) do
      val selected = rtl.copy(enableMisaligned = enabled)
      selected.validateRtl()
      assert(DitDahA1Config.parameter(DitDahA1Config.document(selected)) == selected)
      assert(DitDahA1Config.document(selected)("implementation")("enableMisaligned").bool == enabled)
    for entries <- Seq(1, 2, 4, 6, 8) do
      val selected = rtl.copy(loadQueueEntries = entries, fabricReadSlots = Some(math.min(8, entries + 1)))
      selected.validateRtl()
      assert(DitDahA1Config.parameter(DitDahA1Config.document(selected)) == selected)
      assert(selected.backendCapacity == (6 + entries) * selected.issueWidth)
      assert(DitDahA1Config.document(selected)("implementation")("loadQueueEntries").num == entries)
    rejects { rtl.copy(loadQueueEntries = 0); () }
    rejects { rtl.copy(loadQueueEntries = 3); () }
    rejects { rtl.copy(loadQueueEntries = 5); () }
    rejects { rtl.copy(loadQueueEntries = 9); () }
    rejects { rtl.copy(loadQueueEntries = 2, fabricReadSlots = Some(4)).validateFabric() }
    rejects { rtl.copy(hartCount = 2, fabricReadSlots = Some(0)).validateFabric() }
    rtl.copy(fabricReadSlots = Some(4)).validateCore()
    rejects { rtl.copy(enableBurstRefill = true).validateFrontend() }
    rtl.copy(enableBurstRefill = true).validateBackend()
    rtl.copy(enableBurstRefill = true).validateFabric()
    val burst = rtl.copy(iCacheBytes = 8192, enableBurstRefill = true)
    burst.validateRtl()
    assert(DitDahA1Config.parameter(DitDahA1Config.document(burst)) == burst)
    rejects { rtl.copy(dCacheRefillBytes = 16); () }
    rejects { rtl.copy(dCacheRefillBytes = 64).validateRtl() }
    rtl.copy(dCacheRefillBytes = 64).validateFrontend()
    rtl.copy(dCacheRefillBytes = 64).validateBackend()
    rtl.copy(dCacheRefillBytes = 64).validateFabric()
    for bytes <- Seq(8, 64); instruction <- Seq(false, true) do
      val data = rtl.copy(dCacheBytes = 8192, dCacheRefillBytes = bytes,
        iCacheBytes = if instruction then 8192 else 0, enableBurstRefill = instruction)
      data.validateRtl()
      assert(DitDahA1Config.parameter(DitDahA1Config.document(data)) == data)
      assert(DitDahA1Config.document(data)("implementation")("dCacheRefillBytes").num == bytes)
    for count <- 1 to 16 do rtl.copy(hartCount = count).validateRtl()
    assert(!rtl.enableInterrupts)
    assert(!rtl.enableUserMode)
    val user = rtl.copy(enableUserMode = true)
    user.validateRtl()
    assert(DitDahA1Config.parameter(DitDahA1Config.document(user)) == user)
    assert(DitDahA1Config.document(user)("implementation")("privilege").str == "MU")
    val supervisor = user.copy(enableSupervisorMode = true, enableInterrupts = true)
    supervisor.validateRtl()
    assert(DitDahA1Config.parameter(DitDahA1Config.document(supervisor)) == supervisor)
    assert(DitDahA1Config.document(supervisor)("implementation")("privilege").str == "MSU")
    assert(DitDahA1Config.document(supervisor)("implementation")("instructions").arr.exists(_.str == "sret"))
    assert(!DitDahA1Config.document(user)("implementation")("instructions").arr.exists(_.str == "sret"))
    rejects { supervisor.copy(enableUserMode = false).validateRtl() }
    rejects { supervisor.copy(enableInterrupts = false).validateRtl() }
    val paged = supervisor.copy(virtualAddressBits = 39)
    paged.validateRtl()
    assert(paged.enableTranslation && !supervisor.enableTranslation)
    assert(DitDahA1Config.parameter(DitDahA1Config.document(paged)) == paged)
    assert(DitDahA1Config.document(paged)("implementation")("translation").str == "Sv39/Svade")
    assert(DitDahA1Config.document(paged)("implementation")("instructions").arr.exists(_.str == "sfence.vma"))
    for entries <- Seq(0, 2, 4) do
      val cached = paged.copy(tlbEntries = entries)
      cached.validateCore()
      assert(DitDahA1Config.parameter(DitDahA1Config.document(cached)) == cached)
      assert(DitDahA1Config.document(cached)("implementation")("tlbEntries").num == entries)
    for instruction <- Seq(0, 2, 4, 8, 16); data <- Seq(0, 2, 4, 8, 16); shared <- Seq(0, 2, 4); l2 <- Seq(0, 16, 32, 512, 1024); asid <- Seq(0, 4, 9) do
      val cached = paged.copy(iTlbEntries = instruction, dTlbEntries = data, tlbEntries = shared, l2TlbEntries = l2, asidBits = asid)
      cached.validateCore()
      assert(DitDahA1Config.parameter(DitDahA1Config.document(cached)) == cached)
      assert(DitDahA1Config.document(cached)("implementation")("l2TlbEntries").num == l2)
    for pwc <- Seq(0, 16, 32); l2 <- Seq(0, 32, 512, 1024) do
      val cached = paged.copy(iTlbEntries = 8, dTlbEntries = 8, l2TlbEntries = l2, pwcEntries = pwc, asidBits = 9)
      cached.validateCore()
      assert(DitDahA1Config.parameter(DitDahA1Config.document(cached)) == cached)
      assert(DitDahA1Config.document(cached)("implementation")("pwcEntries").num == pwc)
    rejects { paged.copy(iTlbEntries = 1); () }
    rejects { paged.copy(dTlbEntries = 32); () }
    rejects { paged.copy(l2TlbEntries = 8); () }
    rejects { paged.copy(l2TlbEntries = 64); () }
    rejects { paged.copy(pwcEntries = 8); () }
    rejects { paged.copy(pwcEntries = 64); () }
    rejects { supervisor.copy(iTlbEntries = 2).validateCore() }
    rejects { supervisor.copy(dTlbEntries = 2).validateCore() }
    rejects { supervisor.copy(l2TlbEntries = 16).validateCore() }
    rejects { supervisor.copy(l2TlbEntries = 512).validateCore() }
    rejects { supervisor.copy(pwcEntries = 16).validateCore() }
    rejects { paged.copy(asidBits = 2); () }
    rejects { paged.copy(asidBits = 16); () }
    rejects { supervisor.copy(asidBits = 4).validateCore() }
    rejects { supervisor.copy(asidBits = 4).validateBackend() }
    supervisor.copy(asidBits = 4).validateFrontend()
    supervisor.copy(asidBits = 4).validateFabric()
    rejects { paged.copy(tlbEntries = 1); () }
    rejects { paged.copy(tlbEntries = 8); () }
    rejects { supervisor.copy(tlbEntries = 2).validateCore() }
    supervisor.copy(tlbEntries = 2).validateFrontend()
    supervisor.copy(tlbEntries = 2).validateBackend()
    supervisor.copy(tlbEntries = 2).validateFabric()
    rejects { paged.copy(enableSupervisorMode = false).validateRtl() }
    rejects { paged.copy(enableSupervisorMode = false).validateCore() }
    rejects { paged.copy(enableSupervisorMode = false).validateFrontend() }
    rejects { paged.copy(enableSupervisorMode = false).validateBackend() }
    for hypervisor <- Seq(false, true) do
      val wide = paged.copy(virtualAddressBits = baseline.virtualAddressBits, enableHypervisorMode = hypervisor)
      wide.validateRtl()
      val manifest = DitDahA1Config.document(wide)
      assert(DitDahA1Config.parameter(manifest) == wide)
      assert(manifest("implementation")("translation").str ==
        (if hypervisor then "Sv39/Sv48/Sv39x4/Sv48x4/Svade" else "Sv39/Sv48/Svade"))
      val exts = manifest("implementation")("extensions").arr.map(_.str).toSet
      assert(exts.contains("Smstateen") == hypervisor && exts.contains("Ssstateen") == hypervisor)
    val device = MemoryRegion(base = 0x2000000, size = 65536, executable = false, device = true)
    val platform = rtl.copy(enableInterrupts = true, localInterruptBase = Some(device.base), memoryRegions = rtl.memoryRegions :+ device)
    platform.validateRtl()
    assert(DitDahA1Config.parameter(DitDahA1Config.document(platform)) == platform)
    rejects { platform.copy(enableInterrupts = false).validateFabric() }
    rejects { platform.copy(localInterruptBase = Some(device.base + 4)).validateFabric() }
    rejects { platform.copy(localInterruptBase = Some(-65536)).validateFabric() }
    rejects { platform.copy(localInterruptBase = Some(BigInt(1) << 56)).validateFabric() }
    rejects { platform.copy(memoryRegions = rtl.memoryRegions).validateFabric() }
    rejects { platform.copy(memoryRegions = rtl.memoryRegions :+ device.copy(readable = false)).validateFabric() }
    rejects { platform.copy(memoryRegions = rtl.memoryRegions :+ device.copy(writable = false)).validateFabric() }
    rejects { platform.copy(memoryRegions = rtl.memoryRegions :+ device.copy(size = 32768)).validateFabric() }
    platform.copy(localInterruptBase = Some(-1)).validateCore()
    for entries <- Seq(0, 16, 32) do
      val enabled = rtl.copy(enableInterrupts = true, pmpEntries = entries)
      enabled.validateRtl()
      assert(DitDahA1Config.parameter(DitDahA1Config.document(enabled)) == enabled)
    rtl.copy(axiDataBits = 64).validateRtl()
    for width <- 1 to 3 do
      val cached = rtl.copy(issueWidth = width, iCacheBytes = 8192)
      cached.validateFrontend()
      cached.validateBackend()
      cached.validateCore()
      cached.validateRtl()
      val predicted = cached.copy(enableBranchPrediction = true)
      predicted.validateRtl()
      assert(DitDahA1Config.parameter(DitDahA1Config.document(predicted)) == predicted)
      for entries <- Seq(0, 8, 16, 64, 128, 256, 512) do
        val dynamic = predicted.copy(branchPredictorEntries = entries)
        dynamic.validateRtl()
        dynamic.copy(iCacheBytes = 0).validateRtl()
        assert(DitDahA1Config.parameter(DitDahA1Config.document(dynamic)) == dynamic)
        assert(DitDahA1Config.document(dynamic)("implementation")("branchPredictorEntries").num == entries)
      assert(cached.fetchWords == Seq(1, 4, 4)(width - 1))
      assert((1 << cached.fetchCountBits) > cached.fetchWords)
      assert(cached.copy(iCacheBytes = 0).fetchWords == 1)
    for entries <- Seq(-1, 1, 4, 32) do rejects { rtl.copy(enableBranchPrediction = true, branchPredictorEntries = entries); () }
    rejects { rtl.copy(branchPredictorEntries = 8).validateFrontend() }
    rejects { rtl.copy(branchPredictorEntries = 8).validateBackend() }
    rtl.copy(branchPredictorEntries = 8).validateFabric()
    rejects { rtl.copy(issueWidth = 0); () }
    rejects { rtl.copy(issueWidth = 4); () }
    rejects { rtl.copy(resetVector = 2).validateFrontend() }
    rtl.copy(resetVector = 2, axiDataBits = 512, iCacheBytes = 8192).validateBackend()
    rtl.copy(axiDataBits = 256).validateCore()
    rtl.copy(iCacheBytes = 8192).validateCore()
    rejects { rtl.copy(resetVector = 2).validateCore() }
    rejects { baseline.validateRtl() }
    rejects { rtl.copy(resetVector = 2).validateRtl() }
    for width <- Seq(64, 128, 256, 512) do rtl.copy(axiDataBits = width).validateRtl()
    rejects { rtl.copy(memoryRegions = Seq(MemoryRegion(), MemoryRegion())).validateRtl() }
    rejects { MemoryRegion(device = true); () }
    assert(!MemoryRegion().atomic)
    val atomic = rtl.copy(memoryRegions = Seq(MemoryRegion(atomic = true)))
    assert(DitDahA1Config.parameter(DitDahA1Config.document(atomic)) == atomic)
    rejects { MemoryRegion(atomic = true, readable = false); () }
    rejects { MemoryRegion(atomic = true, writable = false); () }
    rejects { MemoryRegion(atomic = true, device = true, executable = false); () }
    assert(DitDahA1Config.parameter(ujson.Obj("resetAddress" -> "4")).resetVector == 4)
    rejects { DitDahA1Config.parameter(ujson.Obj("resetAddress" -> 4, "resetVector" -> 8)); () }
    assert(DitDahA1Config.document(rtl)("parameters")("resetVector").str == "0")
    assert(DitDahA1Config.document(rtl)("parameters")("memoryRegions")(0)("readable").bool)
    assert(DitDahA1Config.document(rtl)("implementation")("maxInflight").num == 8)
    assert(DitDahA1Config.document(rtl.copy(iCacheBytes = 8192))("implementation")("maxInflight").num == 9)
    assert(DitDahA1Config.document(rtl)("implementation")("pipelineStages").num == 8)
    rejects { DitDahA1Config.parameter(ujson.Obj("memoryRegions" -> ujson.Arr(ujson.Obj("execute" -> false)))); () }
    rejects { rtl.copy(virtualAddressBits = 39).validateRtl() }
    rtl.copy(pmpEntries = 16).validateRtl()
    rtl.copy(pmpEntries = 32).validateRtl()
    rejects { rtl.copy(pmpEntries = 1); () }
    rejects { rtl.copy(pmpEntries = 64).validateRtl() }
    rejects { rtl.copy(pmpEntries = 64).validateFrontend() }
    rejects { rtl.copy(pmpEntries = 64).validateBackend() }
    for bytes <- Seq(0, 8192, 16384, 32768, 65536) do rtl.copy(iCacheBytes = bytes).validateRtl()
    for bytes <- Seq(8192, 16384, 32768, 65536); ways <- Seq(1, 2, 4); writeback <- Seq(false, true) do
      val cached = rtl.copy(dCacheBytes = bytes, dCacheWays = ways, dCacheWriteback = writeback)
      cached.validateRtl()
      assert(DitDahA1Config.parameter(DitDahA1Config.document(cached)) == cached)
    rejects { rtl.copy(dCacheBytes = 12288); () }
    rejects { rtl.copy(dCacheBytes = 4096); () }
    rejects { rtl.copy(dCacheBytes = 131072); () }
    rejects { rtl.copy(dCacheWriteback = true).validateFabric() }
    for ways <- Seq(0, 3, 5, 8) do rejects { rtl.copy(dCacheWays = ways); () }
    rejects { rtl.copy(dCacheWays = 2).validateRtl() }
    rejects { rtl.copy(dCacheWays = 4).validateRtl() }
    rtl.copy(dCacheWays = 2).validateFrontend()
    rtl.copy(dCacheWays = 2).validateBackend()
    rtl.copy(dCacheWays = 2).validateFabric()
    checkCachesAndPrefetch(rtl)
    checkVectorAndCluster(baseline, rtl, debugWindow, device)
    checkExternalChiAndAxi5(baseline, rtl, device)
    println("Configuration contracts passed")

  private def checkCachesAndPrefetch(rtl: DitDahA1Parameter): Unit =
    // Store buffer, write-allocate, L1D MSHRs, and 2-way L1I contracts
    for sb <- Seq(0, 4, 8) do
      val selected = rtl.copy(storeBufferEntries = sb)
      selected.validateRtl()
      assert(DitDahA1Config.parameter(DitDahA1Config.document(selected)) == selected)
      assert(DitDahA1Config.document(selected)("implementation")("storeBufferEntries").num == sb)
    for sb <- Seq(-1, 1, 2, 3, 16) do rejects { rtl.copy(storeBufferEntries = sb); () }
    for ways <- Seq(1, 2) do
      val selected = rtl.copy(iCacheBytes = 8192, iCacheWays = ways)
      selected.validateRtl()
      assert(DitDahA1Config.parameter(DitDahA1Config.document(selected)) == selected)
      assert(DitDahA1Config.document(selected)("implementation")("iCacheWays").num == ways)
    for ways <- Seq(0, 3, 4) do rejects { rtl.copy(iCacheWays = ways); () }
    rejects { rtl.copy(iCacheWays = 2).validateFrontend() }
    for mshrs <- Seq(1, 2, 4, 6, 8) do
      val selected = rtl.copy(dCacheBytes = 8192, dCacheWays = 4, dCacheWriteback = true,
        dCacheWriteAllocate = true, dCacheMshrs = mshrs, storeBufferEntries = 4)
      selected.validateRtl()
      assert(DitDahA1Config.parameter(DitDahA1Config.document(selected)) == selected)
      assert(DitDahA1Config.document(selected)("implementation")("dCacheMshrs").num == mshrs)
      assert(DitDahA1Config.document(selected)("implementation")("dCacheWriteAllocate").bool)
      assert(!selected.enableEarlyLoad)
    for mshrs <- Seq(0, 3, 5, 7, 9) do rejects { rtl.copy(dCacheMshrs = mshrs); () }
    rejects { rtl.copy(enableL1IPrefetch = true).validateFrontend() }
    rejects { rtl.copy(iCacheBytes = 8192, enableL1IPrefetch = true).validateFrontend() }
    rtl.copy(iCacheBytes = 8192, enableBurstRefill = true, enableL1IPrefetch = true).validateRtl()
    rejects { rtl.copy(enableL1DPrefetch = true).validateDataCache() }
    rejects { rtl.copy(dCacheBytes = 8192, dCacheWriteback = true, dCacheRefillBytes = 64, dCacheMshrs = 2, enableL1DPrefetch = true).validateDataCache() }
    val l1PfCfg = rtl.copy(iCacheBytes = 8192, enableBurstRefill = true, enableL1IPrefetch = true,
      dCacheBytes = 8192, dCacheWays = 4, dCacheWriteback = true, dCacheWriteAllocate = true,
      dCacheRefillBytes = 64, dCacheMshrs = 6, loadQueueEntries = 6, enableL1DPrefetch = true)
    l1PfCfg.validateRtl()
    assert(DitDahA1Config.parameter(DitDahA1Config.document(l1PfCfg)) == l1PfCfg)
    rejects { rtl.copy(dCacheMshrs = 2).validateDataCache() }
    rejects { rtl.copy(dCacheWriteAllocate = true).validateDataCache() }
    rejects { rtl.copy(dCacheBytes = 8192, dCacheWriteAllocate = true).validateDataCache() }
    assert(!rtl.copy(dCacheBytes = 8192, loadQueueEntries = 2, storeBufferEntries = 4).enableEarlyLoad)
    assert(!rtl.copy(dCacheBytes = 8192, loadQueueEntries = 2, dCacheMshrs = 2).enableEarlyLoad)
    rejects { MemoryRegion(device = true, executable = false, dataCacheable = true); () }
    assert(DitDahA1Config.parameter(DitDahA1Config.document(rtl.copy(memoryRegions = Seq(MemoryRegion(dataCacheable = true))))).memoryRegions.head.dataCacheable)
    for bytes <- Seq(0, 131072) do rtl.copy(l2CacheBytes = bytes).validateRtl()
    rejects { rtl.copy(l2CacheBytes = 262144).validateRtl() }
    rtl.copy(l2CacheBytes = 262144).validateFrontend()
    rtl.copy(l2CacheBytes = 262144).validateBackend()
    rtl.copy(l2CacheBytes = 262144).validateFabric()
    rejects { rtl.copy(memoryRegions = Seq.empty).validateRtl() }
    rejects { rtl.copy(memoryRegions = Seq(MemoryRegion(executable = false))).validateRtl() }
    rejects { rtl.copy(memoryRegions = Seq(MemoryRegion(base = (BigInt(1) << 56) - 8, size = 16))); () }

  private def checkVectorAndCluster(
    baseline: DitDahA1Parameter,
    rtl: DitDahA1Parameter,
    debugWindow: DitDahA1Parameter,
    device: MemoryRegion
  ): Unit =
    // Vector configuration contracts
    assert(!baseline.enableVector)
    assert(baseline.vectorLanes == 0)
    assert(!DitDahA1Config.document(baseline)("implementation")("extensions").arr.exists(_.str == "V"))
    val vecBase = rtl.copy(floatingPointBits = 64, enableVector = true)
    assert(vecBase.vectorVlen == 512 && vecBase.vectorDlen == 512 && vecBase.vectorLanes == 8)
    assert(vecBase.vectorQueueEntries == 8 && vecBase.vectorMemBits == 256 && vecBase.vectorFmaPipes == 1)
    vecBase.validateRtl()
    assert(DitDahA1Config.parameter(DitDahA1Config.document(vecBase)) == vecBase)
    val vecDualFma = vecBase.copy(vectorFmaPipes = 2)
    vecDualFma.validateRtl()
    assert(DitDahA1Config.parameter(DitDahA1Config.document(vecDualFma)) == vecDualFma)
    assert(DitDahA1Config.document(vecDualFma)("implementation")("vectorFmaPipes").num == 2)
    val vecExts = DitDahA1Config.document(vecBase.copy(enableZfhmin = true, enableZfbfmin = true, enableZvfhmin = true, enableZvfh = true, enableZvfbfmin = true, enableZvfbfwma = true, enableZvbb = true))("implementation")("extensions").arr.map(_.str).toSet
    assert(Set("V", "Zvkt", "Zvfhmin", "Zvfh", "Zvfbfmin", "Zvfbfwma", "Zvbb").subsetOf(vecExts))
    rejects { vecBase.copy(enableZvfh = true); () }
    rejects { vecBase.copy(enableZvfbfwma = true); () }
    rejects { vecBase.copy(enableZfbfmin = true, enableZvfbfwma = true); () }
    rejects { vecBase.copy(enableZvfbfmin = true, enableZvfbfwma = true); () }
    for vlen <- Seq(128, 256, 512, 1024, 2048); dlen <- Seq(64, 128, 256, 512, 1024, 2048) if dlen <= vlen do
      val memBits = Seq(64, 128, 256, 512).filter(_ <= dlen).last
      for q <- Seq(1, 4, 8) do
        val cfg = rtl.copy(floatingPointBits = 64, enableVector = true, vectorVlen = vlen, vectorDlen = dlen, vectorQueueEntries = q, vectorMemBits = memBits)
        cfg.validateRtl()
        assert(cfg.vectorLanes == dlen / 64)
        assert(cfg.vectorLaneDepth == 32 * (vlen / dlen))
        assert(StorageArray.addressBits(cfg.vectorLaneDepth, 64) == cfg.vectorLaneAddrBits)
        assert(DitDahA1Config.parameter(DitDahA1Config.document(cfg)) == cfg)
    rejects { rtl.copy(floatingPointBits = 0, enableVector = true).validateBackend() }
    rejects { rtl.copy(floatingPointBits = 32, enableVector = true).validateBackend() }
    rejects { rtl.copy(floatingPointBits = 64, enableVector = true, vectorVlen = 64); () }
    rejects { rtl.copy(floatingPointBits = 64, enableVector = true, vectorVlen = 4096); () }
    rejects { rtl.copy(floatingPointBits = 64, enableVector = true, vectorDlen = 32); () }
    rejects { rtl.copy(floatingPointBits = 64, enableVector = true, vectorVlen = 256, vectorDlen = 512); () }
    rejects { rtl.copy(floatingPointBits = 64, enableVector = true, vectorVlen = 128, vectorDlen = 64, vectorMemBits = 128); () }
    rejects { rtl.copy(floatingPointBits = 64, enableVector = true, vectorQueueEntries = 2); () }
    rejects { rtl.copy(floatingPointBits = 64, enableVector = true, vectorMemBits = 32); () }
    rejects { rtl.copy(floatingPointBits = 64, enableVector = true, vectorFmaPipes = 0); () }
    rejects { rtl.copy(floatingPointBits = 64, enableVector = true, vectorFmaPipes = 3); () }
    rejects { rtl.copy(floatingPointBits = 64, enableZvfhmin = true); () }
    rejects { rtl.copy(floatingPointBits = 64, enableZvfh = true); () }
    rejects { rtl.copy(floatingPointBits = 64, enableZvfbfmin = true); () }
    rejects { rtl.copy(floatingPointBits = 64, enableZvfbfwma = true); () }
    rejects { rtl.copy(floatingPointBits = 64, enableZvbb = true); () }
    // Cluster interconnect and CoherentLink configuration contracts
    assert(!baseline.clusterInterconnect && baseline.clusterCount == 0 && baseline.probeDataBits == 64)
    for harts <- Seq(1, 2, 3, 4, 8, 15, 16); cbits <- Seq(128, 256); l2 <- Seq(0, 131072, 262144, 524288) do
      val cl = rtl.copy(hartCount = harts, dCacheBytes = 8192, dCacheWriteback = true,
        clusterInterconnect = true, coherentDataBits = cbits, l2CacheBytes = l2)
      cl.validateRtl()
      assert(cl.clusterCount == (harts + 3) / 4 && cl.probeDataBits == cbits)
      assert(cl.coherentLinkParameter.lineBeats == 512 / cbits)
      assert(DitDahA1Config.parameter(DitDahA1Config.document(cl)) == cl)
      assert(DitDahA1Config.document(cl)("implementation")("clusterCount").num == (harts + 3) / 4)
    val l3Cfg = rtl.copy(hartCount = 16, dCacheBytes = 8192, dCacheWriteback = true,
      clusterInterconnect = true, l2CacheBytes = 262144, l3CacheBytes = 2097152)
    l3Cfg.validateRtl()
    assert(DitDahA1Config.parameter(DitDahA1Config.document(l3Cfg)) == l3Cfg)
    rtl.copy(hartCount = 5, dCacheBytes = 8192, dCacheWriteback = true,
      clusterInterconnect = true, l3CacheBytes = 524288).validateRtl()
    for harts <- Seq(1, 4); l3 <- Seq(524288, 1048576, 2097152, 4194304); mp <- Seq(1, 2, 4) do
      val scL3 = rtl.copy(hartCount = harts, dCacheBytes = 8192, dCacheWriteback = true,
        clusterInterconnect = true, l2CacheBytes = 262144, l3CacheBytes = l3, axiMemPorts = mp)
      scL3.validateRtl()
      assert(DitDahA1Config.parameter(DitDahA1Config.document(scL3)) == scL3)
      assert(DitDahA1Config.document(scL3)("implementation")("l3CacheBytes").num == l3)
    rtl.copy(hartCount = 4, dCacheBytes = 8192, dCacheWriteback = true,
      clusterInterconnect = true, l2CacheBytes = 262144, l3CacheBytes = 1048576,
      enableCoherentDmaPort = true, axiMemPorts = 1).validateRtl()
    rejects { rtl.copy(coherentDataBits = 64); () }
    rejects { rtl.copy(coherentDataBits = 512); () }
    rejects { rtl.copy(l3CacheBytes = 524288).validateRtl() }
    rejects { rtl.copy(clusterInterconnect = true).validateRtl() }
    rejects { rtl.copy(dCacheBytes = 8192, clusterInterconnect = true).validateRtl() }
    rejects { rtl.copy(hartCount = 4, dCacheBytes = 8192, dCacheWriteback = true,
      clusterInterconnect = true, l3CacheBytes = 524288, enableCoherentDmaPort = true, axiMemPorts = 2).validateRtl() }
    rejects { rtl.copy(dCacheBytes = 8192, dCacheWriteback = true,
      clusterInterconnect = true, l2CacheBytes = 1048576).validateRtl() }
    rejects { rtl.copy(l3CacheBytes = 262144); () }
    // AXI split-MMIO, write-combining, multi-port interleaved memory, and coherent DMA contracts
    assert(!baseline.enableSplitMmioAxi && !baseline.enableAxiWriteCombine &&
      baseline.axiMemPorts == 1 && !baseline.enableCoherentDmaPort)
    rejects { rtl.copy(axiDataBits = 1024); () }
    rejects { rtl.copy(axiMemPorts = 3); () }
    rejects { rtl.copy(axiMemPorts = 8); () }
    rejects { rtl.copy(axiMemPorts = 2).validateRtl() }
    rejects { rtl.copy(enableCoherentDmaPort = true).validateRtl() }
    rejects { rtl.copy(hartCount = 8, dCacheBytes = 8192, dCacheWriteback = true,
      clusterInterconnect = true, axiMemPorts = 4).validateRtl() }
    rejects { rtl.copy(hartCount = 4, dCacheBytes = 8192, dCacheWriteback = true,
      clusterInterconnect = true, enableAxiWriteCombine = true).validateRtl() }
    assert(rtl.copy(dCacheBytes = 8192, loadQueueEntries = 2).enableEarlyLoad)
    assert(!rtl.copy(hartCount = 2, dCacheBytes = 8192, loadQueueEntries = 2).enableEarlyLoad)
    assert(!rtl.copy(hartCount = 1, dCacheBytes = 8192, dCacheWriteback = true, loadQueueEntries = 2,
      clusterInterconnect = true).enableEarlyLoad)
    assert(!rtl.copy(hartCount = 1, dCacheBytes = 8192, dCacheWriteback = true, loadQueueEntries = 2,
      clusterInterconnect = true, enableCoherentDmaPort = true).enableEarlyLoad)
    rtl.copy(hartCount = 5, iCacheBytes = 8192, dCacheBytes = 8192, dCacheWriteback = true,
      loadQueueEntries = 2, issueWidth = 2, clusterInterconnect = true).validateRtl()
    for mp <- Seq(1, 2, 4); width <- Seq(256, 512) do
      val c4 = rtl.copy(hartCount = 4, dCacheBytes = 8192, dCacheWriteback = true,
        clusterInterconnect = true, axiDataBits = width, axiMemPorts = mp,
        enableSplitMmioAxi = true, enableCoherentDmaPort = true)
      c4.validateRtl()
      assert(DitDahA1Config.parameter(DitDahA1Config.document(c4)) == c4)
      val c16 = rtl.copy(hartCount = 16, dCacheBytes = 8192, dCacheWriteback = true,
        clusterInterconnect = true, axiDataBits = width, axiMemPorts = mp,
        enableSplitMmioAxi = true, enableCoherentDmaPort = true, l3CacheBytes = 2097152)
      c16.validateRtl()
      assert(DitDahA1Config.parameter(DitDahA1Config.document(c16)) == c16)
    rtl.copy(hartCount = 8, dCacheBytes = 8192, dCacheWriteback = true,
      clusterInterconnect = true, axiDataBits = 512, axiMemPorts = 2,
      enableSplitMmioAxi = true, enableCoherentDmaPort = true).validateRtl()
    rtl.copy(enableSplitMmioAxi = true, enableAxiWriteCombine = true, axiDataBits = 256).validateRtl()
    // Multi-outstanding DMA, multi-slot AXI write, and L2 prefetcher contracts
    assert(baseline.axiWriteSlots == 1 && baseline.dmaMaxOutstanding == 1 && !baseline.enableL2Prefetch)
    rejects { rtl.copy(axiWriteSlots = 0); () }
    rejects { rtl.copy(axiWriteSlots = 3); () }
    rejects { rtl.copy(dmaMaxOutstanding = 0); () }
    rejects { rtl.copy(dmaMaxOutstanding = 3); () }
    rejects { rtl.copy(axiWriteSlots = 2).validateRtl() }
    rejects { rtl.copy(dmaMaxOutstanding = 2).validateRtl() }
    rejects { rtl.copy(enableL2Prefetch = true).validateRtl() }
    rejects { rtl.copy(hartCount = 4, dCacheBytes = 8192, dCacheWriteback = true,
      clusterInterconnect = true, dmaMaxOutstanding = 2).validateRtl() }
    for ws <- Seq(1, 2, 4); dmo <- Seq(1, 2, 4); pf <- Seq(false, true) do
      val cfg = rtl.copy(hartCount = 4, dCacheBytes = 8192, dCacheWriteback = true,
        clusterInterconnect = true, axiDataBits = 256, axiWriteSlots = ws,
        enableCoherentDmaPort = true, dmaMaxOutstanding = dmo, enableL2Prefetch = pf)
      cfg.validateRtl()
      assert(DitDahA1Config.parameter(DitDahA1Config.document(cfg)) == cfg)
      assert(cfg.axiIdBits >= (if math.max(ws, dmo) <= 2 then 1 else 2))
    rejects { rtl.copy(enableSupervisorExternalInterrupt = true) }
    rejects { rtl.copy(enableAclintSswi = true) }
    rejects { rtl.copy(asyncTimeTick = true) }
    rejects { rtl.copy(plicSources = 0) }
    rejects { rtl.copy(plicPriorityBits = 9) }
    val platformOpts = rtl.copy(
      hartCount = 4, enableUserMode = true, enableSupervisorMode = true, enableInterrupts = true,
      enableCounters = true, localInterruptBase = Some(BigInt("02000000", 16)),
      enableSupervisorExternalInterrupt = true, enableAclintSswi = true, asyncTimeTick = true,
      enableExternalResetVector = true, enableHartStatusPins = true, plicSources = 31, plicPriorityBits = 3,
      dCacheBytes = 8192, dCacheWriteback = true, clusterInterconnect = true,
      memoryRegions = rtl.memoryRegions :+ MemoryRegion(
        base = BigInt("02000000", 16), size = BigInt("10000", 16),
        readable = true, writable = true, executable = false, atomic = false, device = true, dataCacheable = false
      )
    )
    platformOpts.validateRtl()
    assert(DitDahA1Config.parameter(DitDahA1Config.document(platformOpts)) == platformOpts)
    for tc <- Seq(0, 2, 4, 8) do
      val selected = rtl.copy(triggerCount = tc, enableHwTrace = tc != 0)
      selected.validateRtl()
      assert(DitDahA1Config.parameter(DitDahA1Config.document(selected)) == selected)
      assert(DitDahA1Config.document(selected)("implementation")("extensions").arr.exists(_.str == "Sdtrig") == (tc > 0))
    for bad <- Seq(-1, 1, 3, 6, 16) do rejects { rtl.copy(triggerCount = bad); () }
    rejects { rtl.copy(enableDebugSba = true); () }
    val debugFull = debugWindow.copy(enableJtag = true, jtagIdcode = Some(1L),
      triggerCount = 4, enableDebugSba = true, enableHwTrace = true)
    debugFull.validateRtl()
    assert(DitDahA1Config.parameter(DitDahA1Config.document(debugFull)) == debugFull)
    // RAS, ECC, RERI, Smrnmi, power control, per-hart reset, and DFT contracts
    assert(!baseline.enableSmrnmi && !baseline.enableCacheEcc && baseline.reriRecords == 0 &&
      !baseline.enablePowerControl && !baseline.enablePerHartReset && !baseline.enableDft)
    for recs <- Seq(0, 1, 4, 8) do
      val ras = rtl.copy(enableSmrnmi = true, rnmiVector = 0x100, enableCacheEcc = true,
        reriRecords = recs, enablePowerControl = true, enablePerHartReset = true, enableDft = true)
      ras.validateRtl()
      assert(DitDahA1Config.parameter(DitDahA1Config.document(ras)) == ras)
      assert(DitDahA1Config.document(ras)("implementation")("extensions").arr.exists(_.str == "Smrnmi"))
      assert(DitDahA1Config.document(ras)("implementation")("instructions").arr.exists(_.str == "mnret"))
      assert(DitDahA1Config.document(ras)("implementation")("reriRecords").num == recs)
    rejects { rtl.copy(reriRecords = -1); () }
    rejects { rtl.copy(reriRecords = 9); () }
    rejects { rtl.copy(rnmiVector = -4); () }
    rejects { rtl.copy(rnmiVector = 1); () }
    rejects { rtl.copy(enableSmrnmi = true, rnmiVector = 2).validateCore() }
    rtl.copy(enableC = true, enableSmrnmi = true, rnmiVector = 2).validateCore()
    val ringRas = rtl.copy(hartCount = 8, dCacheBytes = 8192, dCacheWriteback = true,
      clusterInterconnect = true, enableSmrnmi = true, enablePerHartReset = true, enableDft = true)
    ringRas.validateRtl()
    assert(DitDahA1Config.parameter(DitDahA1Config.document(ringRas)) == ringRas)
    assert(!baseline.enableChiSysco && !baseline.axiNonSecure && !baseline.enableAlwaysOnClock &&
      !baseline.enableBootStraps && !baseline.enableCoreStatus)
    val tapeoutCfg = rtl.copy(
      dCacheBytes = 8192, dCacheWriteback = true, clusterInterconnect = true,
      chiInterconnect = true, coherentDataBits = 256, axiMemPorts = 1,
      enablePowerControl = true, enableDft = true, enableChiSysco = true,
      axiNonSecure = true, enableAlwaysOnClock = true, enableBootStraps = true,
      enableCoreStatus = true
    )
    tapeoutCfg.validateRtl()
    assert(DitDahA1Config.parameter(DitDahA1Config.document(tapeoutCfg)) == tapeoutCfg)
    rejects { rtl.copy(enableChiSysco = true); () }
    // CHI-E interconnect configuration contracts
    assert(!baseline.chiInterconnect && baseline.chiTopology == "Crossbar" &&
      baseline.chiPipelineStages == 1 && baseline.chiLCreditDepth == 4)
    for topo <- Seq("Crossbar", "Ring"); stages <- 0 to 4; harts <- Seq(1, 4, 8, 16) do
      val chiCfg = rtl.copy(
        hartCount = harts, dCacheBytes = 8192, dCacheWriteback = true,
        clusterInterconnect = true, chiInterconnect = true,
        chiTopology = topo, chiPipelineStages = stages, chiLCreditDepth = 2 * stages + 2,
        coherentDataBits = 256, axiDataBits = 64, axiMemPorts = 1, enableCoherentDmaPort = true
      )
      chiCfg.validateRtl()
      assert(DitDahA1Config.parameter(DitDahA1Config.document(chiCfg)) == chiCfg)
      val impl = DitDahA1Config.document(chiCfg)("implementation")
      assert(impl("chiInterconnect").bool && impl("chiTopology").str == topo &&
        impl("chiPipelineStages").num == stages && impl("chiLCreditDepth").num == 2 * stages + 2)
    rejects { rtl.copy(chiTopology = "Mesh"); () }
    rejects { rtl.copy(chiPipelineStages = -1); () }
    rejects { rtl.copy(chiPipelineStages = 5); () }
    rejects { rtl.copy(chiLCreditDepth = 1); () }
    rejects { rtl.copy(chiLCreditDepth = 16); () }
    rejects { rtl.copy(chiPipelineStages = 2, chiLCreditDepth = 5); () }
    rejects { rtl.copy(chiInterconnect = true).validateRtl() }
    rejects { rtl.copy(dCacheBytes = 8192, dCacheWriteback = true, clusterInterconnect = true,
      chiInterconnect = true, coherentDataBits = 128).validateRtl() }
    rejects { rtl.copy(hartCount = 4, dCacheBytes = 8192, dCacheWriteback = true, clusterInterconnect = true,
      chiInterconnect = true, axiMemPorts = 2).validateRtl() }
    rejects { rtl.copy(hartCount = 8, dCacheBytes = 8192, dCacheWriteback = true, clusterInterconnect = true,
      chiInterconnect = true, l3CacheBytes = 524288).validateRtl() }
    rejects { debugFull.copy(hartCount = 4, dCacheBytes = 8192, dCacheWriteback = true, clusterInterconnect = true,
      chiInterconnect = true, coherentDataBits = 256).validateRtl() }

  private def checkExternalChiAndAxi5(baseline: DitDahA1Parameter, rtl: DitDahA1Parameter, device: MemoryRegion): Unit =
    assert(baseline.externalChiMode == "None" && !baseline.externalChiPeerRnf && !baseline.externalChiPeerRni &&
      baseline.externalChiNodeId == 0 && !baseline.externalAxi5 && baseline.axi5Atomic && baseline.axi5Wakeup && !baseline.axi5Poison)
    val chiBase = rtl.copy(
      hartCount = 4, dCacheBytes = 8192, dCacheWriteback = true,
      clusterInterconnect = true, chiInterconnect = true, coherentDataBits = 256,
      axiDataBits = 128, axiMemPorts = 1, enableInterrupts = true, enableCounters = true
    )
    for nid <- 0 to 3 do
      val extRnfCfg = chiBase.copy(externalChiMode = "ExposeRnf", externalChiNodeId = nid)
      extRnfCfg.validateRtl()
      assert(extRnfCfg.isExternalChiRnf && !extRnfCfg.hasExternalAxiPort)
      assert(DitDahA1Config.parameter(DitDahA1Config.document(extRnfCfg)) == extRnfCfg)
      val impl = DitDahA1Config.document(extRnfCfg)("implementation")
      assert(impl("externalChiMode").str == "ExposeRnf" && impl("externalChiNodeId").num == nid)
    for (pRnf, pRni) <- Seq((true, false), (false, true), (true, true)); axi5 <- Seq(false, true); poison <- Seq(false, true) do
      val peerCfg = chiBase.copy(
        hartCount = if pRnf then 12 else 16,
        externalChiMode = "ExposeCoherentPeer",
        externalChiPeerRnf = pRnf,
        externalChiPeerRni = pRni,
        enableCoherentDmaPort = true,
        externalAxi5 = axi5,
        axi5Atomic = true,
        axi5Wakeup = true,
        axi5Poison = poison
      )
      peerCfg.validateRtl()
      assert(peerCfg.isExternalChiPeer && peerCfg.hasExternalAxiPort)
      assert(DitDahA1Config.parameter(DitDahA1Config.document(peerCfg)) == peerCfg)
      val impl = DitDahA1Config.document(peerCfg)("implementation")
      assert(impl("externalChiPeerRnf").bool == pRnf && impl("externalChiPeerRni").bool == pRni)
      assert(impl("externalAxi5").bool == axi5 && impl("axi5Poison").bool == (axi5 && poison))
    val extSnfCfg = chiBase.copy(hartCount = 8, externalChiMode = "ExposeSnf", enableCoherentDmaPort = true)
    extSnfCfg.validateRtl()
    assert(extSnfCfg.isExternalChiSnf && !extSnfCfg.hasExternalAxiPort)
    assert(DitDahA1Config.parameter(DitDahA1Config.document(extSnfCfg)) == extSnfCfg)
    for atom <- Seq(false, true); wake <- Seq(false, true); pois <- Seq(false, true) do
      val a5 = chiBase.copy(externalAxi5 = true, axi5Atomic = atom, axi5Wakeup = wake, axi5Poison = pois)
      a5.validateRtl()
      assert(a5.axi5Parameter.isAxi4Compatible == (!atom && !wake && !pois))
      assert(DitDahA1Config.parameter(DitDahA1Config.document(a5)) == a5)
    rejects { rtl.copy(externalChiMode = "Invalid"); () }
    rejects { rtl.copy(externalChiPeerRnf = true); () }
    rejects { rtl.copy(externalChiPeerRni = true); () }
    rejects { rtl.copy(externalChiMode = "ExposeCoherentPeer"); () }
    rejects { rtl.copy(externalChiNodeId = 1); () }
    rejects { chiBase.copy(externalChiMode = "ExposeRnf", externalChiNodeId = -1); () }
    rejects { chiBase.copy(externalChiMode = "ExposeRnf", externalChiNodeId = 4); () }
    rejects { chiBase.copy(externalChiMode = "ExposeRnf", externalChiNodeId = 16); () }
    rejects { chiBase.copy(externalChiMode = "ExposeRnf", externalChiNodeId = 128); () }
    rejects { rtl.copy(externalAxi5 = true).validateRtl() }
    rejects { rtl.copy(dCacheBytes = 8192, dCacheWriteback = true, clusterInterconnect = true, externalAxi5 = true).validateRtl() }
    rejects { rtl.copy(dCacheBytes = 8192, dCacheWriteback = true, clusterInterconnect = true, externalChiMode = "ExposeSnf").validateRtl() }
    rejects { chiBase.copy(hartCount = 8, externalChiMode = "ExposeRnf").validateRtl() }
    rejects { chiBase.copy(externalChiMode = "ExposeRnf", enableCoherentDmaPort = true).validateRtl() }
    rejects { chiBase.copy(externalChiMode = "ExposeRnf", enableSplitMmioAxi = true).validateRtl() }
    rejects { chiBase.copy(externalChiMode = "ExposeRnf", externalAxi5 = true).validateRtl() }
    rejects { chiBase.copy(externalChiMode = "ExposeRnf", localInterruptBase = Some(device.base), memoryRegions = chiBase.memoryRegions :+ device).validateRtl() }
    rejects { chiBase.copy(externalChiMode = "ExposeSnf", enableSplitMmioAxi = true).validateRtl() }
    rejects { chiBase.copy(externalChiMode = "ExposeSnf", externalAxi5 = true).validateRtl() }
    rejects { chiBase.copy(externalChiMode = "ExposeSnf", localInterruptBase = Some(device.base), memoryRegions = chiBase.memoryRegions :+ device).validateRtl() }
    rejects { chiBase.copy(hartCount = 16, externalChiMode = "ExposeCoherentPeer", externalChiPeerRnf = true).validateRtl() }
    rejects { chiBase.copy(externalChiMode = "ExposeCoherentPeer", externalChiPeerRnf = true, enableChiSysco = true).validateRtl() }
