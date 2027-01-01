// SPDX-FileCopyrightText: 2026 Huang Rui <vowstar@gmail.com>
// SPDX-License-Identifier: MIT
package com.vowstar.ditdah.a1

import java.nio.file.{Files, Path}

object DitDahA1Config:
  private[a1] def readBigInt(v: ujson.Value): BigInt = v match
    case ujson.Str(s) => BigInt(s)
    case ujson.Num(n) =>
      require(n.isWhole && math.abs(n) <= (1L << 53).toDouble, "Use a decimal string for integers outside the exact JSON number range")
      BigInt(n.toLong)
    case other => upickle.default.read[BigInt](other)

  def parameter(input: ujson.Value): DitDahA1Parameter =
    val original = if input.obj.contains("parameters") then input("parameters") else input
    val payload = ujson.read(ujson.write(original))
    if payload.obj.contains("resetAddress") then
      require(!payload.obj.contains("resetVector"), "Specify only resetVector")
      payload("resetVector") = payload.obj.remove("resetAddress").get
    val unknown = payload.obj.keySet.toSet -- DitDahA1Parameter().productElementNames.toSet
    require(unknown.isEmpty, "Unknown configuration fields: " + unknown.toSeq.sorted.mkString(", "))
    payload.obj.get("memoryRegions").foreach { regions =>
      val fields = MemoryRegion().productElementNames.toSet
      regions.arr.foreach { region =>
        val unknownRegion = region.obj.keySet.toSet -- fields
        require(unknownRegion.isEmpty, "Unknown memory region fields: " + unknownRegion.toSeq.sorted.mkString(", "))
      }
    }
    upickle.default.read[DitDahA1Parameter](payload)

  def document(parameter: DitDahA1Parameter): ujson.Value =
    val modes = if parameter.virtualAddressBits == 48 then Seq("Sv39", "Sv48") else Seq("Sv39")
    val translation = if !parameter.enableTranslation then "Bare" else
      (modes ++ (if parameter.enableHypervisorMode then modes.map(_ + "x4") else Seq.empty) :+ "Svade").mkString("/")
    ujson.Obj(
      "product" -> parameter.productName,
      "schemaVersion" -> 2,
      "status" -> "development",
      "implementation" -> ujson.Obj(
        "extensions" -> ujson.Arr.from(Seq("I", "Zicsr", "Zifencei", "Zihintpause", "Zihintntl", "Zkt") ++ (if parameter.enableM then Seq("M") else Seq.empty) ++ (if parameter.enableA then Seq("A") else Seq.empty) ++ (if parameter.enableC then Seq("C") else Seq.empty) ++ (if parameter.floatingPointBits == 64 then Seq("F", "D") else if parameter.floatingPointBits == 32 then Seq("F") else Seq.empty) ++ Seq("Zba" -> parameter.enableZba, "Zbb" -> parameter.enableZbb, "Zbc" -> parameter.enableZbc, "Zbs" -> parameter.enableZbs, "Zicond" -> parameter.enableZicond, "Zimop" -> parameter.enableZimop, "Zcb" -> parameter.enableZcb, "Zcmop" -> parameter.enableZcmop, "Zfa" -> parameter.enableZfa, "Zfhmin" -> (parameter.enableZfhmin || parameter.enableZfh), "Zfh" -> parameter.enableZfh, "Zfbfmin" -> parameter.enableZfbfmin,
          "Zicbop" -> true, "Zicboz" -> parameter.enableZicboz, "Zicbom" -> parameter.enableZicbom,
          "Zic64b" -> (parameter.enableZicboz || parameter.enableZicbom),
          "Zawrs" -> parameter.enableZawrs, "Zicntr" -> parameter.enableCounters, "Zihpm" -> parameter.enableCounters, "Sscounterenw" -> (parameter.enableCounters && parameter.enableSupervisorMode),
          "Sscofpmf" -> (parameter.enableCounters && parameter.hpmCounters > 0 && parameter.enableInterrupts),
          "Sstc" -> (parameter.enableSstc && parameter.enableCounters && parameter.enableSupervisorMode && parameter.enableInterrupts),
          "Shvsatpa" -> parameter.enableHypervisorMode, "Shgatpa" -> parameter.enableHypervisorMode,
          "H" -> parameter.enableHypervisorMode, "Smstateen" -> parameter.enableHypervisorMode,
          "Ssstateen" -> parameter.enableHypervisorMode, "Svinval" -> parameter.enableSvinval, "Svpbmt" -> parameter.enableSvpbmt,
          "Svnapot" -> parameter.enableSvnapot, "Ssnpm" -> parameter.enableSsnpm,
          "Supm" -> parameter.enableSsnpm,
          "V" -> parameter.enableVector, "Zvkt" -> parameter.enableVector,
          "Zvfhmin" -> (parameter.enableZvfhmin || parameter.enableZvfh), "Zvfh" -> parameter.enableZvfh,
          "Zvfbfmin" -> parameter.enableZvfbfmin, "Zvfbfwma" -> parameter.enableZvfbfwma,
          "Zvbb" -> parameter.enableZvbb,
          "Sdtrig" -> (parameter.triggerCount > 0),
          "Smrnmi" -> parameter.enableSmrnmi).collect { case (name, true) => name }),
        "instructions" -> ujson.Arr.from(DitDahA1Isa.instructions(parameter) ++ (if parameter.enableSupervisorMode then DitDahA1Isa.supervisorInstructions else Seq.empty) ++ (if parameter.enableTranslation || parameter.enableSvinval then Seq("sfence.vma") else Seq.empty) ++ (if parameter.enableSvinval then Seq("sinval.vma", "sfence.w.inval", "sfence.inval.ir") else Seq.empty) ++ (if parameter.enableJtag then DitDahA1Isa.debugInstructions else Seq.empty) ++ (if parameter.enableSmrnmi then Seq("mnret") else Seq.empty)),
        "privilege" -> (if parameter.enableSupervisorMode then "MSU" else if parameter.enableUserMode then "MU" else "M"), "issueWidth" -> parameter.issueWidth, "maxInflight" -> parameter.maxInflight,
        "pipelineStages" -> parameter.pipelineStages, "backendCapacity" -> parameter.backendCapacity, "frontendCapacity" -> parameter.frontendCapacity,
        "fetchWords" -> parameter.fetchWords,
        "translation" -> translation,
        "tlbEntries" -> (if parameter.enableTranslation then parameter.tlbEntries else 0),
        "asidBits" -> (if parameter.enableTranslation then parameter.asidBits else 0),
        "iTlbEntries" -> (if parameter.enableTranslation then parameter.iTlbEntries else 0),
        "dTlbEntries" -> (if parameter.enableTranslation then parameter.dTlbEntries else 0),
        "l2TlbEntries" -> (if parameter.enableTranslation then parameter.l2TlbEntries else 0),
        "pwcEntries" -> (if parameter.enableTranslation then parameter.pwcEntries else 0),
        "atomicTranslationEntries" -> parameter.atomicTranslationEntries,
        "fabricReadSlots" -> parameter.resolvedFabricReadSlots,
        "loadQueueEntries" -> parameter.loadQueueEntries,
        "storeBufferEntries" -> parameter.storeBufferEntries,
        "iCacheWays" -> (if parameter.iCacheBytes != 0 then parameter.iCacheWays else 0),
        "dCacheWays" -> (if parameter.dCacheBytes != 0 then parameter.dCacheWays else 0),
        "dCacheWriteAllocate" -> (parameter.dCacheBytes != 0 && parameter.dCacheWriteAllocate),
        "dCacheWritebackBufferEntries" -> parameter.resolvedWritebackBufferEntries,
        "dCacheMshrs" -> (if parameter.dCacheBytes != 0 then parameter.dCacheMshrs else 0),
        "enableMisaligned" -> parameter.enableMisaligned,
        "enableBranchPrediction" -> parameter.enableBranchPrediction,
        "branchPredictorEntries" -> parameter.branchPredictorEntries,
        "dCacheRefillBytes" -> (if parameter.dCacheBytes != 0 then parameter.dCacheRefillBytes else 0),
        "enableBurstRefill" -> parameter.enableBurstRefill,
        "enableVector" -> parameter.enableVector,
        "vectorVlen" -> (if parameter.enableVector then parameter.vectorVlen else 0),
        "vectorDlen" -> (if parameter.enableVector then parameter.vectorDlen else 0),
        "vectorLanes" -> parameter.vectorLanes,
        "vectorQueueEntries" -> (if parameter.enableVector then parameter.vectorQueueEntries else 0),
        "vectorMemBits" -> (if parameter.enableVector then parameter.vectorMemBits else 0),
        "vectorFmaPipes" -> (if parameter.enableVector then parameter.vectorFmaPipes else 0),
        "clusterInterconnect" -> parameter.clusterInterconnect,
        "chiInterconnect" -> parameter.chiInterconnect,
        "chiTopology" -> (if parameter.chiInterconnect then parameter.chiTopology else ""),
        "chiPipelineStages" -> (if parameter.chiInterconnect then parameter.chiPipelineStages else 0),
        "chiLCreditDepth" -> (if parameter.chiInterconnect then parameter.chiLCreditDepth else 0),
        "externalChiMode" -> (if parameter.chiInterconnect then parameter.externalChiMode else "None"),
        "externalChiPeerRnf" -> (parameter.isExternalChiPeer && parameter.externalChiPeerRnf),
        "externalChiPeerRni" -> (parameter.isExternalChiPeer && parameter.externalChiPeerRni),
        "externalChiNodeId" -> (if parameter.isExternalChiRnf then parameter.externalChiNodeId else 0),
        "enableChiSysco" -> parameter.enableChiSysco,
        "axiNonSecure" -> parameter.axiNonSecure,
        "externalAxi5" -> parameter.externalAxi5,
        "axi5Atomic" -> parameter.effectiveAxi5Atomic,
        "axi5Wakeup" -> parameter.effectiveAxi5Wakeup,
        "axi5Poison" -> parameter.effectiveAxi5Poison,
        "clusterCount" -> parameter.clusterCount,
        "coherentDataBits" -> (if parameter.clusterInterconnect then parameter.coherentDataBits else 0),
        "l3CacheBytes" -> (if parameter.clusterInterconnect then parameter.l3CacheBytes else 0),
        "enableSplitMmioAxi" -> parameter.enableSplitMmioAxi,
        "enableAxiWriteCombine" -> parameter.enableAxiWriteCombine,
        "axiMemPorts" -> parameter.axiMemPorts,
        "axiWriteSlots" -> parameter.axiWriteSlots,
        "enableCoherentDmaPort" -> parameter.enableCoherentDmaPort,
        "dmaMaxOutstanding" -> parameter.dmaMaxOutstanding,
        "enableL1IPrefetch" -> parameter.enableL1IPrefetch,
        "enableL1DPrefetch" -> parameter.enableL1DPrefetch,
        "enableL2Prefetch" -> parameter.enableL2Prefetch,
        "triggerCount" -> parameter.triggerCount,
        "enableDebugSba" -> parameter.enableDebugSba,
        "enableHwTrace" -> parameter.enableHwTrace,
        "enableSmrnmi" -> parameter.enableSmrnmi,
        "enableCacheEcc" -> parameter.enableCacheEcc,
        "reriRecords" -> parameter.reriRecords,
        "enablePowerControl" -> parameter.enablePowerControl,
        "enableAlwaysOnClock" -> parameter.enableAlwaysOnClock,
        "enableBootStraps" -> parameter.enableBootStraps,
        "enableCoreStatus" -> parameter.enableCoreStatus,
        "enablePerHartReset" -> parameter.enablePerHartReset,
        "enableDft" -> parameter.enableDft,
        "isaComplete" -> false
      ),
      "target" -> ujson.Obj(
        "isa" -> "RV64GCB", "maxHartCount" -> 16,
        "xlen" -> parameter.xlen,
        "registerCount" -> parameter.registerCount,
        "issueWidth" -> 3,
        "pipelineStages" -> parameter.pipelineStages,
        "cacheLineBytes" -> parameter.cacheLineBytes
      ),
      "parameters" -> upickle.default.writeJs(parameter)
    )

  def main(args: Array[String]): Unit =
    if args.sameElements(Array("--check")) then
      DitDahA1ParameterCheck.run()
      return
    var parameter = DitDahA1Parameter.uncached.copy(virtualAddressBits = DitDahA1Parameter().virtualAddressBits,
      enableUserMode = true, enableSupervisorMode = true, enableInterrupts = true)
    var rtl = false
    var output = Path.of("result", "ditdah_a1_config.json")
    var index = 0
    while index < args.length do
      args(index) match
        case "--rtl" =>
          rtl = true
          index += 1
        case "--config" if index + 1 < args.length =>
          val input = ujson.read(Files.readString(Path.of(args(index + 1))))
          parameter = DitDahA1Config.parameter(input)
          index += 2
        case "--output" if index + 1 < args.length =>
          output = Path.of(args(index + 1))
          index += 2
        case _ =>
          throw IllegalArgumentException("Usage: configure-ditdah-a1 [--rtl] [--config input.json] [--output config.json] | --check")
    if rtl then parameter.validateRtl()
    Option(output.toAbsolutePath.getParent).foreach(Files.createDirectories(_))
    Files.writeString(output, ujson.write(document(parameter), indent = 2) + "\n")
    println(output)
