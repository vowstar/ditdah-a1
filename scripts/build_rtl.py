# SPDX-FileCopyrightText: 2026 Huang Rui <vowstar@gmail.com>
# SPDX-License-Identifier: MIT
"""Generate a validated processor configuration and its RTL."""

import argparse
import json
import os
import re
from pathlib import Path
import shutil
import subprocess
import tempfile
from time import monotonic

from artifact_cache import artifact, cache_key, copy_file, digest, measure, tool, write_json


def source_hashes():
    paths = sorted(Path("ditdah_a1/src").rglob("*.scala")) + sorted(p for p in Path("rtl").rglob("*") if p.is_file()) + [
        Path(name) for name in ("flake.nix", "flake.lock", "scripts/build_rtl.py", "scripts/artifact_cache.py")]
    return {str(path): digest(path) for path in paths}


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--config", type=Path)
    parser.add_argument("--output", type=Path, default=Path("result/rtl"))
    trace_options = parser.add_mutually_exclusive_group()
    trace_options.add_argument("--trace", action="store_true", default=None)
    trace_options.add_argument("--no-trace", action="store_false", dest="trace")
    formal_options = parser.add_mutually_exclusive_group()
    formal_options.add_argument("--formal-layers", action="store_true", default=None)
    formal_options.add_argument("--no-formal-layers", action="store_false", dest="formal_layers")
    parser.add_argument("--top", choices=["DitDahA1", "DitDahA1Core", "DitDahA1Backend", "DitDahA1Gpr", "DitDahA1Frontend", "DitDahA1MulDiv", "DitDahA1BitManipUnit", "DitDahA1Axi", "DitDahA1MemoryFabric", "DitDahA1MemoryArbiter", "DitDahA1ReadQueue", "DitDahA1Fetch", "DitDahA1Lsu", "DitDahA1Translation", "DitDahA1LocalInterrupts", "DitDahA1Plic", "DitDahA1Csr", "DitDahA1Triggers", "DitDahA1DataCache", "DitDahA1Coherence", "DitDahA1CoherentLinkSlice", "DitDahA1ClusterL2Bank", "DitDahA1ClusterCrossbar", "DitDahA1Cluster", "DitDahA1ClusterRouter", "DitDahA1HomeNode", "DitDahA1ClusterRing", "DitDahA1CoherentLinkAxiBridge", "DitDahA1WriteCombiner", "DitDahA1DmaCoherenceBridge", "DitDahA1SingleClusterDmaCoord", "DitDahA1SharedCache", "DitDahA1JtagDtm", "DitDahA1DmiBridge", "DitDahA1DebugModule", "DitDahA1VectorVrf", "DitDahA1VectorInt", "DitDahA1VectorFp", "DitDahA1VectorPerm", "DitDahA1VectorLsu", "DitDahA1VectorTop", "DitDahA1Ecc64", "DitDahA1Ecc32", "DitDahA1Reri", "DitDahA1PowerCtrl", "DitDahA1HartResetFence"], default="DitDahA1")
    total_start = monotonic()
    args = parser.parse_args()
    hashes = source_hashes()
    output = args.output.resolve()
    output.mkdir(parents=True, exist_ok=True)
    scratch = os.environ.get("DITDAH_SCRATCH_DIR") or None
    scratch = scratch if scratch and Path(scratch).is_dir() and os.access(scratch, os.W_OK) else None
    with tempfile.TemporaryDirectory(prefix="ditdah-a1-", dir=scratch) as directory:
        work = Path(directory)
        scope = {"DitDahA1Core": "core", "DitDahA1Backend": "backend", "DitDahA1Gpr": "gpr", "DitDahA1Frontend": "frontend", "DitDahA1MulDiv": "backend", "DitDahA1BitManipUnit": "backend", "DitDahA1Axi": "fabric", "DitDahA1MemoryFabric": "fabric", "DitDahA1MemoryArbiter": "fabric", "DitDahA1ReadQueue": "fabric", "DitDahA1LocalInterrupts": "localInterrupts", "DitDahA1Plic": "fabric", "DitDahA1Csr": "backend", "DitDahA1Triggers": "backend", "DitDahA1DataCache": "dataCache", "DitDahA1Coherence": "coherence", "DitDahA1CoherentLinkSlice": "fabric", "DitDahA1ClusterL2Bank": "fabric", "DitDahA1ClusterCrossbar": "fabric", "DitDahA1Cluster": "system", "DitDahA1ClusterRouter": "fabric", "DitDahA1HomeNode": "fabric", "DitDahA1ClusterRing": "system", "DitDahA1CoherentLinkAxiBridge": "fabric", "DitDahA1WriteCombiner": "fabric", "DitDahA1DmaCoherenceBridge": "fabric", "DitDahA1SingleClusterDmaCoord": "fabric", "DitDahA1SharedCache": "sharedCache", "DitDahA1VectorVrf": "vector", "DitDahA1VectorInt": "vector", "DitDahA1VectorFp": "vector", "DitDahA1VectorPerm": "vector", "DitDahA1VectorLsu": "vector", "DitDahA1VectorTop": "vector", "DitDahA1Ecc64": "ras", "DitDahA1Ecc32": "ras", "DitDahA1Reri": "ras", "DitDahA1PowerCtrl": "ras", "DitDahA1HartResetFence": "ras"}.get(args.top, "system")
        if args.top in ("DitDahA1JtagDtm", "DitDahA1DmiBridge"):
            scope = "debugTransport"
        if args.top == "DitDahA1DebugModule":
            scope = "debugModule"
        tools = {name: tool(name, "--version") for name in ("firld", "firtool")}
        tools.update(java=tool(os.environ.get("DITDAH_JAVA", "java"), "-version"),
                     scala=tool("scala-cli", "version", "--cli-version"),
                     configure=tool("configure-ditdah-a1"), elaborate=tool("elaborate-ditdah-a1"))
        config_path = args.config.resolve() if args.config else None
        config_digest = digest(config_path) if config_path else None
        timing = dict(configure=0., elaborate=0., lower=0.)
        manifest_box = {}
        config_key = cache_key(
            "config",
            sources=list(hashes.items()),
            rtl=(scope == "system"),
            config=config_digest,
            tools={k: tools[k] for k in ("java", "scala", "configure")},
            jvm=os.environ.get("JAVA_TOOL_OPTIONS"),
        )

        def generate_config(payload):
            command = ["configure-ditdah-a1", "--output", str(payload / "manifest.json")]
            if scope == "system":
                command += ["--rtl"]
            if config_path:
                command += ["--config", str(config_path)]
            with measure(timing, "configure"):
                subprocess.run(command, check=True)

        def config_names(payload):
            json.loads((payload / "manifest.json").read_text())
            return ["manifest.json"]

        def install_config(payload, receipt):
            manifest_box["value"] = json.loads((payload / "manifest.json").read_text())

        config_res = artifact("config", config_key, generate_config, config_names, install_config)
        if config_path and digest(config_path) != config_digest:
            raise RuntimeError("Config changed during RTL build")
        timing["configCache"] = config_res["cache"]
        manifest = manifest_box["value"]
        trace = manifest["parameters"]["enableTrace"] if args.trace is None else args.trace
        manifest["parameters"]["enableTrace"] = trace
        formal_layers = manifest["parameters"].get("enableFormalLayers", False) if args.formal_layers is None else args.formal_layers
        manifest["parameters"]["enableFormalLayers"] = formal_layers
        manifest["top"] = args.top
        manifest["validationScope"] = scope
        manifest["implementation"]["hartCount"] = manifest["parameters"]["hartCount"] if args.top == "DitDahA1" else int(args.top == "DitDahA1Core")
        params = manifest["parameters"]
        native_vector = params["enableVector"] and 64 < params["vectorMemBits"] <= params["axiDataBits"]
        requesters = (2 + int(native_vector)) * params["hartCount"]
        if args.top == "DitDahA1ReadQueue":
            requesters = 2 * params["hartCount"]
        manifest["implementation"]["fabricRequesters"] = requesters if args.top in (
            "DitDahA1", "DitDahA1MemoryFabric", "DitDahA1MemoryArbiter", "DitDahA1ReadQueue") else 0
        if args.top not in ("DitDahA1", "DitDahA1MemoryFabric", "DitDahA1ReadQueue"):
            manifest["implementation"]["fabricReadSlots"] = 0
        manifest["implementation"]["enableBranchPrediction"] = bool(manifest["parameters"]["enableBranchPrediction"] and args.top in ("DitDahA1", "DitDahA1Core", "DitDahA1Frontend"))
        manifest["implementation"]["branchPredictorEntries"] = manifest["parameters"]["branchPredictorEntries"] if args.top in ("DitDahA1", "DitDahA1Core", "DitDahA1Frontend") else 0
        manifest["implementation"]["pmpEntries"] = 0 if scope in ("fabric", "localInterrupts", "gpr", "sharedCache") else manifest["parameters"]["pmpEntries"]
        manifest["implementation"]["pmpState"] = bool(manifest["implementation"]["pmpEntries"] and args.top in ("DitDahA1", "DitDahA1Core", "DitDahA1Backend"))
        manifest["implementation"]["machineInterrupts"] = bool(manifest["parameters"]["enableInterrupts"] and args.top in ("DitDahA1", "DitDahA1Core", "DitDahA1Backend"))
        manifest["implementation"]["localInterrupts"] = bool(manifest["parameters"]["localInterruptBase"] and args.top in ("DitDahA1", "DitDahA1MemoryFabric", "DitDahA1LocalInterrupts"))
        manifest["implementation"]["iCacheBytes"] = manifest["parameters"]["iCacheBytes"] if args.top in ("DitDahA1", "DitDahA1Core", "DitDahA1Frontend", "DitDahA1Fetch") else 0
        manifest["implementation"]["tlbEntries"] = manifest["parameters"]["tlbEntries"] if args.top in ("DitDahA1", "DitDahA1Core", "DitDahA1Translation") else 0
        for key in ("iTlbEntries", "dTlbEntries"):
            manifest["implementation"][key] = manifest["parameters"][key] if args.top in ("DitDahA1", "DitDahA1Core", "DitDahA1Translation") else 0
        if args.top not in ("DitDahA1", "DitDahA1Core", "DitDahA1Translation"):
            manifest["implementation"]["atomicTranslationEntries"] = 0
        manifest["implementation"]["asidBits"] = manifest["parameters"]["asidBits"] if args.top in ("DitDahA1", "DitDahA1Core", "DitDahA1Backend", "DitDahA1Csr", "DitDahA1Translation") else 0
        manifest["implementation"]["enableBurstRefill"] = bool(manifest["parameters"]["enableBurstRefill"] and args.top in ("DitDahA1", "DitDahA1Core", "DitDahA1Frontend", "DitDahA1Fetch", "DitDahA1InstructionCache", "DitDahA1MemoryFabric", "DitDahA1Memory", "DitDahA1Axi"))
        manifest["implementation"]["dCacheBytes"] = manifest["parameters"]["dCacheBytes"] if args.top in ("DitDahA1", "DitDahA1DataCache") else 0
        manifest["implementation"]["dCacheWays"] = manifest["parameters"]["dCacheWays"] if manifest["implementation"]["dCacheBytes"] else 0
        manifest["implementation"]["l2CacheBytes"] = manifest["parameters"]["l2CacheBytes"] if args.top in ("DitDahA1", "DitDahA1SharedCache") else 0
        manifest["implementation"]["dCacheRefillBytes"] = manifest["parameters"]["dCacheRefillBytes"] if manifest["implementation"]["dCacheBytes"] else 0
        manifest["implementation"]["dataCoherence"] = args.top == "DitDahA1Coherence" or bool(manifest["parameters"]["dCacheBytes"] and args.top in ("DitDahA1", "DitDahA1MemoryFabric"))
        has_gpr = args.top in ("DitDahA1", "DitDahA1Core", "DitDahA1Backend", "DitDahA1Gpr")
        manifest["implementation"]["gprReadPorts"] = 2 * manifest["parameters"]["issueWidth"] if has_gpr else 0
        manifest["implementation"]["gprWritePorts"] = manifest["parameters"]["issueWidth"] if has_gpr else 0
        if scope in ("debugTransport", "debugModule") or args.top == "DitDahA1MemoryArbiter":
            for field in ("extensions", "instructions"):
                manifest["implementation"][field] = []
            manifest["implementation"]["pmpEntries"] = 0
        manifest["sourceHashes"] = hashes
        parameter = work / "parameter.json"
        parameter.write_text(json.dumps(manifest["parameters"]))
        env = dict(os.environ, DITDAH_A1_SOURCE=str(Path("ditdah_a1/src").resolve()),
                   DITDAH_A1_GENERATOR="DitDahA1Module" if args.top == "DitDahA1" else args.top)
        link = ["--base-circuit", args.top, "--no-mangle", "--emit-bytecode"]
        lowering_opts = "noAlwaysComb,disallowLocalVariables,locationInfoStyle=none"
        lower = ["--split-verilog", "-disable-all-randomization"]
        if formal_layers:
            lower.append("--verification-flavor=sva")
            lowering_opts = "verifLabels," + lowering_opts
        lower.append(f"--lowering-options={lowering_opts}")
        manifest["firtoolVersion"] = tools["firtool"][-1]
        key = cache_key("rtl", sources=list(hashes.items()), manifest=manifest, tools=tools,
                        link=link, lower=lower, jvm=os.environ.get("JAVA_TOOL_OPTIONS"))

        def is_formal_file(name: str) -> bool:
            return "_Formal" in name or "-Formal" in name

        def is_dv_file(name: str) -> bool:
            return (
                not is_formal_file(name)
                and (name.endswith("_DV.sv") or name.endswith("-DV.sv") or name.startswith("ref_"))
            )

        def generate(generated):
            with measure(timing, "elaborate"):
                subprocess.run(["elaborate-ditdah-a1", "design", str(parameter)], cwd=work, env=env, check=True)
            with measure(timing, "lower"):
                subprocess.run(["firld", *map(str, sorted(work.glob("*.mlirbc"))), *link,
                                "-o", str(work / "linked.mlirbc")], check=True)
                subprocess.run(["firtool", str(work / "linked.mlirbc"), *lower, "-o", generated], check=True)
            dv_files = []
            formal_files = []
            for path in sorted(generated.iterdir()):
                if not path.is_file():
                    continue
                if is_formal_file(path.name):
                    if formal_layers:
                        formal_files.append(path)
                    else:
                        path.unlink()
                elif is_dv_file(path.name):
                    if trace:
                        dv_files.append(path)
                    else:
                        path.unlink()
            if dv_files:
                dv_dir = generated / "dv"
                dv_dir.mkdir(exist_ok=True)
                for path in dv_files:
                    path.rename(dv_dir / path.name)
                dv_list = sorted(p.name for p in dv_dir.glob("*.sv") if not p.name.startswith("ref_"))
                if dv_list:
                    (dv_dir / "filelist.f").write_text("\n".join(dv_list) + "\n")
            if formal_files:
                formal_dir = generated / "formal"
                formal_dir.mkdir(exist_ok=True)
                for path in formal_files:
                    path.rename(formal_dir / path.name)
                all_formal = sorted(p.name for p in formal_dir.glob("*.sv"))
                safety_list = [n for n in all_formal if "Formal_Safety" in n or "Formal-Safety" in n]
                assume_list = [n for n in all_formal if "Formal_Assume" in n or "Formal-Assume" in n]
                cover_list = [n for n in all_formal if "Formal_Cover" in n or "Formal-Cover" in n]
                liveness_list = [n for n in all_formal if "Formal_Liveness" in n or "Formal-Liveness" in n]
                (formal_dir / "filelist.f").write_text("\n".join(all_formal) + "\n")
                for fname, entries in (
                    ("safety.f", safety_list),
                    ("assume.f", assume_list),
                    ("cover.f", cover_list),
                    ("liveness.f", liveness_list),
                ):
                    if entries:
                        (formal_dir / fname).write_text("\n".join(entries) + "\n")
            need_scalar_fpu = manifest["parameters"]["floatingPointBits"] and (generated / "DitDahA1Backend.sv").exists()
            need_vector_fpu = manifest["parameters"]["enableVector"] and (
                (generated / "DitDahA1VectorFp.sv").exists()
                or (generated / "DitDahA1VectorTop.sv").exists()
                or (generated / "DitDahA1Backend.sv").exists()
            )
            if need_scalar_fpu or need_vector_fpu:
                library = Path("rtl/ieee754")
                def inline(path):
                    def header(match):
                        include = next((folder / match[1] for folder in (library / "RISCV", library) if (folder / match[1]).is_file()), None)
                        assert include is not None, "Missing arithmetic header"
                        return inline(include)
                    return re.sub(r'`include "([^"]+)"', header, path.read_text())
                if need_scalar_fpu:
                    (generated / "DitDahA1Fpu.sv").write_bytes(Path("rtl/DitDahA1Fpu.sv").read_bytes())
                if need_vector_fpu:
                    (generated / "DitDahA1VectorFpu.sv").write_bytes(Path("rtl/DitDahA1VectorFpu.sv").read_bytes())
                (generated / "DitDahA1FloatLibrary.sv").write_text("\n".join(inline(path) for path in sorted(library.rglob("*.v"))))
            if manifest["parameters"].get("enableDft") and (
                (generated / "DitDahA1JtagDtm.sv").exists()
                or (generated / "DitDahA1DmiBridge.sv").exists()
            ):
                (generated / "DitDahA1ClockMux.sv").write_bytes(Path("rtl/DitDahA1ClockMux.sv").read_bytes())
            files = sorted(path.name for path in generated.glob("*.sv"))
            (generated / "filelist.f").write_text("\n".join(files) + "\n")
            (generated / "ditdah_a1_config.json").write_text(json.dumps(manifest, indent=2) + "\n")
            if source_hashes() != hashes:
                raise RuntimeError("Sources changed during RTL generation")

        def names(generated):
            files = (generated / "filelist.f").read_text().splitlines()
            if (not files or files != sorted(p.name for p in generated.glob("*.sv"))
                    or args.top + ".sv" not in files
                    or json.loads((generated / "ditdah_a1_config.json").read_text()) != manifest):
                raise ValueError("Invalid generated RTL")
            result = [*files, "filelist.f", "ditdah_a1_config.json"]
            for sub in ("dv", "formal"):
                sub_dir = generated / sub
                if sub_dir.is_dir():
                    result.extend(sorted(p.relative_to(generated).as_posix() for p in sub_dir.rglob("*") if p.is_file()))
            return result

        def install(generated, receipt):
            for path in output.glob("ref_*.sv"):
                path.unlink()
            for path in output.glob("*_DV.sv"):
                path.unlink()
            for path in output.glob("layers-*.sv"):
                path.unlink()
            for sub in ("dv", "formal"):
                if (output / sub).is_dir():
                    shutil.rmtree(output / sub)
            previous = output / "filelist.f"
            if previous.exists():
                for name in set(previous.read_text().splitlines()) - set(names(generated)):
                    if Path(name).name == name and name.endswith(".sv"):
                        (output / name).unlink(missing_ok=True)
            for name, _ in receipt["files"]:
                copy_file(generated / name, output / name)

        timing.update(artifact("rtl", key, generate, names, install))
        if source_hashes() != hashes:
            raise RuntimeError("Sources changed during RTL build")
        timing["total"] = monotonic() - total_start
        write_json(output / "build-timing.json", timing)
    print(output)


if __name__ == "__main__":
    main()
