#!/usr/bin/env python3
# SPDX-FileCopyrightText: 2026 Huang Rui <vowstar@gmail.com>
# SPDX-License-Identifier: MIT

"""Build, verify, finalize, and publish DitDah-A1 release RTL archives."""

from __future__ import annotations

import argparse
import gzip
import hashlib
import io
import json
import os
from pathlib import Path, PurePosixPath
import re
import subprocess
import sys
import tarfile
import tempfile
import time
from typing import Any


ROOT = Path(__file__).resolve().parents[1]
PROFILES_PATH = ROOT / "release" / "profiles.json"
HARDFLOAT_WAIVER = ROOT / "release" / "hardfloat_lint.vlt"

VERSION_RE = re.compile(r"v(?:0|[1-9][0-9]*)[.](?:0|[1-9][0-9]*)[.](?:0|[1-9][0-9]*)")
SHA40_RE = re.compile(r"[0-9a-f]{40}")
SV_NAME_RE = re.compile(r"[A-Za-z0-9_]+[.]sv")
MODULE_DECL_RE = re.compile(r"(?m)^\s*module\s+([A-Za-z_][A-Za-z0-9_$]*)\b")

FORBIDDEN_PATH_TOKENS = (
    "/home/",
    "/Users/",
    "/tmp/",
    "/var/tmp/",
    "/nix/store/",
    "/github/workspace/",
    "@[",
)
UNPATCHED_X_RE = re.compile(r"Memory\s*\[_(?:R0_addr|RW0_raddr)_d0\]\s*:\s*(?:[0-9]*'bx|'x)\s*;")
BEHAVIORAL_BX_RE = re.compile(r"'bx\s*;")
RAW_MEMORY_ARRAY_RE = re.compile(r"(?m)^\s*reg\s+(?:\[[0-9]+:0\]\s+)?Memory\s*\[0:[0-9]+\]\s*;")
FORBIDDEN_SVA_RE = re.compile(
    r"\b(?:assert|assume|cover)\s+property\b|^\s*bind\s+[A-Za-z_]",
    re.MULTILINE,
)
FORBIDDEN_FILENAME_RE = re.compile(
    r"(?:^|/)(?:layers-|ref_)|(?:_DV|-DV|_Formal|-Formal)[.]sv$|(?:^|/)build-timing[.]json$"
)
FORBIDDEN_PORT_RE = re.compile(r"\b(?:trace_|hwTrace_|rvfi_|eccInject_)")


def digest(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def scratch_dir() -> str | None:
    candidate = os.environ.get("DITDAH_SCRATCH_DIR") or None
    if candidate and Path(candidate).is_dir() and os.access(candidate, os.W_OK):
        return candidate
    return None


def load_profiles(path: Path = PROFILES_PATH) -> dict[str, Any]:
    spec = json.loads(path.read_text(encoding="utf-8"))
    if spec.get("schemaVersion") != 1 or spec.get("top") != "DitDahA1":
        raise ValueError("Unsupported release profile schema")
    profiles = spec.get("profiles")
    if not isinstance(profiles, list) or not profiles:
        raise ValueError("Release profiles list must be non-empty")
    seen: set[str] = set()
    for profile in profiles:
        name = profile.get("name", "")
        if not re.fullmatch(r"[a-z0-9-]+", name) or name in seen:
            raise ValueError(f"Invalid or duplicate profile name: {name!r}")
        seen.add(name)
        if not isinstance(profile.get("config"), dict):
            raise ValueError(f"Profile {name} is missing config object")
    if not spec.get("rva23MandatoryExtensions") or not spec.get("rva23Translation"):
        raise ValueError("Release profile spec must declare RVA23 expectations")
    return spec


def profile_names(spec: dict[str, Any] | None = None) -> tuple[str, ...]:
    loaded = load_profiles() if spec is None else spec
    return tuple(profile["name"] for profile in loaded["profiles"])


def archive_name(version: str, profile: str) -> str:
    return f"ditdah-a1-{version}-{profile}.tar.gz"


def asset_names(version: str, spec: dict[str, Any] | None = None) -> tuple[str, ...]:
    return tuple(archive_name(version, name) for name in profile_names(spec)) + ("SHA256SUMS",)


def checksums(directory: Path, names: tuple[str, ...] | list[str]) -> str:
    return "".join(f"{digest((directory / name).read_bytes())}  {name}\n" for name in names)


def asset_digests(
    directory: Path, version: str, spec: dict[str, Any] | None = None
) -> dict[str, str]:
    names = asset_names(version, spec)
    entries = list(directory.iterdir())
    if {path.name for path in entries} != set(names) or any(
        path.is_symlink() or not path.is_file() for path in entries
    ):
        raise ValueError("Unexpected release files")
    if (directory / "SHA256SUMS").read_text(encoding="utf-8") != checksums(directory, names[:-1]):
        raise ValueError("Release checksums do not match the archives")
    return {name: "sha256:" + digest((directory / name).read_bytes()) for name in names}


def validate_profile_manifest(
    profile: dict[str, Any], cfg_doc: dict[str, Any], spec: dict[str, Any]
) -> None:
    name = profile["name"]
    params = cfg_doc.get("parameters")
    impl = cfg_doc.get("implementation")
    if not isinstance(params, dict) or not isinstance(impl, dict):
        raise ValueError(f"Invalid configuration document for {name}")
    for flag in ("enableTrace", "enableFormalLayers", "enableHwTrace", "enableCacheEcc"):
        if params.get(flag) is not False:
            raise ValueError(f"Profile {name} must disable {flag}")
    if params.get("reriRecords") != 0:
        raise ValueError(f"Profile {name} must set reriRecords to 0")
    for key, expected in profile["config"].items():
        if key == "memoryRegions":
            actual_regions = params.get("memoryRegions")
            if not isinstance(actual_regions, list) or len(actual_regions) != len(expected):
                raise ValueError(f"Profile {name} memoryRegions count mismatch")
            for idx, exp_region in enumerate(expected):
                for rkey, rval in exp_region.items():
                    if actual_regions[idx].get(rkey) != rval:
                        raise ValueError(f"Profile {name} memoryRegions[{idx}].{rkey} mismatch")
        elif params.get(key) != expected:
            raise ValueError(
                f"Profile {name} parameter {key} mismatch: expected {expected!r}, got {params.get(key)!r}"
            )
    if impl.get("translation") != profile["expectTranslation"]:
        raise ValueError(
            f"Profile {name} translation mismatch: expected {profile['expectTranslation']!r}, "
            f"got {impl.get('translation')!r}"
        )
    if profile.get("expectRva23"):
        exts = set(impl.get("extensions", ()))
        missing = sorted(set(spec["rva23MandatoryExtensions"]) - exts)
        if missing:
            raise ValueError(f"Profile {name} missing mandatory RVA23S64 extensions: {missing}")
        if impl.get("translation") != spec["rva23Translation"]:
            raise ValueError(f"Profile {name} must support {spec['rva23Translation']}")
        if impl.get("privilege") != "MSU":
            raise ValueError(f"Profile {name} must enable MSU privilege modes")
        if impl.get("enableMisaligned") is not True:
            raise ValueError(f"Profile {name} must enable misaligned scalar memory accesses")
        if impl.get("enableVector") is not True:
            raise ValueError(f"Profile {name} must enable RVV 1.0")
        if impl.get("issueWidth") != 3:
            raise ValueError(f"Profile {name} must use issueWidth 3")


def validate_rel_path(rel: str) -> None:
    if (
        not rel
        or rel.startswith("/")
        or rel.endswith("/")
        or "\\" in rel
        or any(seg in ("", ".", "..") for seg in rel.split("/"))
        or PurePosixPath(rel).as_posix() != rel
    ):
        raise ValueError(f"Unsafe or non-canonical archive member path: {rel!r}")


def _skip_ws_and_comments(text: str, pos: int) -> int:
    n = len(text)
    while pos < n:
        if text[pos].isspace():
            pos += 1
        elif text.startswith("//", pos):
            nl = text.find("\n", pos)
            pos = n if nl == -1 else nl + 1
        elif text.startswith("/*", pos):
            end = text.find("*/", pos + 2)
            if end == -1:
                raise ValueError("Unterminated block comment in module header")
            pos = end + 2
        else:
            break
    return pos


def _scan_balanced_parens(text: str, pos: int) -> int:
    if pos >= len(text) or text[pos] != "(":
        raise ValueError("Expected '(' in module header")
    depth = 0
    n = len(text)
    while pos < n:
        ch = text[pos]
        if text.startswith("//", pos):
            nl = text.find("\n", pos)
            pos = n if nl == -1 else nl + 1
            continue
        if text.startswith("/*", pos):
            end = text.find("*/", pos + 2)
            if end == -1:
                raise ValueError("Unterminated block comment in module header")
            pos = end + 2
            continue
        if ch == "(":
            depth += 1
        elif ch == ")":
            depth -= 1
            if depth == 0:
                return pos + 1
        pos += 1
    raise ValueError("Unbalanced parentheses in module header")


def extract_module_header(text: str, top: str) -> str:
    match = re.search(rf"(?m)^\s*module\s+{re.escape(top)}\b", text)
    if not match:
        raise ValueError(f"Top module {top} declaration missing from {top}.sv")
    pos = _skip_ws_and_comments(text, match.end())
    if pos < len(text) and text[pos] == "#":
        pos = _skip_ws_and_comments(text, pos + 1)
        pos = _scan_balanced_parens(text, pos)
        pos = _skip_ws_and_comments(text, pos)
    end_ports = _scan_balanced_parens(text, pos)
    after_ports = _skip_ws_and_comments(text, end_ports)
    if after_ports >= len(text) or text[after_ports] != ";":
        raise ValueError(f"Top module {top} header missing terminating ';'")
    return text[match.start() : end_ports]


def audit_staged_files(files: dict[str, bytes], top: str) -> None:
    if not files:
        raise ValueError("Staged release file set is empty")
    for rel_name in files:
        validate_rel_path(rel_name)
        if FORBIDDEN_FILENAME_RE.search(rel_name):
            raise ValueError(f"Forbidden DV/formal/timing artifact in release: {rel_name}")

    for required in ("filelist.f", "ditdah_a1_config.json", "fpga_memory_manifest.json", "manifest.json", "LICENSE"):
        if required not in files:
            raise ValueError(f"Missing required release file: {required}")

    fl_text = files["filelist.f"].decode("utf-8")
    fl_entries = fl_text.splitlines()
    if not fl_entries or fl_entries != sorted(set(fl_entries)) or fl_text != "\n".join(fl_entries) + "\n":
        raise ValueError("filelist.f must be non-empty, unique, sorted, and newline-terminated")
    if f"{top}.sv" not in fl_entries:
        raise ValueError(f"filelist.f is missing top module {top}.sv")
    for entry in fl_entries:
        if not SV_NAME_RE.fullmatch(entry):
            raise ValueError(f"Invalid SystemVerilog filename in filelist.f: {entry}")
        if entry not in files:
            raise ValueError(f"filelist.f references missing file: {entry}")

    sv_files = sorted(name for name in files if name.endswith(".sv"))
    if sv_files != fl_entries:
        raise ValueError("Staged SystemVerilog files do not match filelist.f")

    if "DitDahA1FloatLibrary.sv" in fl_entries and "LICENSES/BSD-3-Clause.txt" not in files:
        raise ValueError("DitDahA1FloatLibrary.sv requires LICENSES/BSD-3-Clause.txt")

    allowed_non_sv = {
        "filelist.f",
        "ditdah_a1_config.json",
        "fpga_memory_manifest.json",
        "manifest.json",
        "LICENSE",
    }
    if "DitDahA1FloatLibrary.sv" in fl_entries:
        allowed_non_sv.add("LICENSES/BSD-3-Clause.txt")
    actual_non_sv = {name for name in files if not name.endswith(".sv")}
    if actual_non_sv != allowed_non_sv:
        extra = sorted(actual_non_sv - allowed_non_sv)
        missing = sorted(allowed_non_sv - actual_non_sv)
        raise ValueError(f"Unexpected non-SV release files (missing={missing}, unexpected={extra})")

    fpga_manifest = json.loads(files["fpga_memory_manifest.json"].decode("utf-8"))
    if "inputDir" in fpga_manifest:
        raise ValueError("fpga_memory_manifest.json must not include inputDir")

    seen_modules: set[str] = set()
    for rel_name, raw in sorted(files.items()):
        text = raw.decode("utf-8")
        for token in FORBIDDEN_PATH_TOKENS:
            if token in text:
                raise ValueError(f"Private path or location leak ({token}) in {rel_name}")
        if rel_name.endswith(".sv"):
            if UNPATCHED_X_RE.search(text) or BEHAVIORAL_BX_RE.search(text):
                raise ValueError(f"Raw behavioral StorageArray X-read found in {rel_name}")
            if RAW_MEMORY_ARRAY_RE.search(text):
                raise ValueError(f"Unannotated behavioral StorageArray found in {rel_name}")
            if FORBIDDEN_SVA_RE.search(text):
                raise ValueError(f"Forbidden SVA or bind directive found in {rel_name}")
            for mod in MODULE_DECL_RE.findall(text):
                if mod in seen_modules:
                    raise ValueError(f"Duplicate module declaration {mod} in {rel_name}")
                seen_modules.add(mod)

    top_text = files[f"{top}.sv"].decode("utf-8")
    header = extract_module_header(top_text, top)
    port_match = FORBIDDEN_PORT_RE.search(header)
    if port_match:
        raise ValueError(f"Forbidden trace or fault-injection port ({port_match.group(0)}) in {top}.sv")
    if re.search(r"(?i)\b\w*trace\w*\b", header):
        raise ValueError(f"Forbidden trace identifier in {top}.sv top ports")


def write_deterministic_tar(output: Path, prefix: str, files: dict[str, bytes]) -> None:
    with (
        output.open("xb") as stream,
        gzip.GzipFile(fileobj=stream, filename="", mode="wb", mtime=0) as compressed,
        tarfile.open(fileobj=compressed, mode="w", format=tarfile.USTAR_FORMAT) as pack,
    ):
        for rel_name in sorted(files):
            data = files[rel_name]
            info = tarfile.TarInfo(f"{prefix}/{rel_name}")
            info.size = len(data)
            info.mode = 0o644
            info.mtime = 0
            info.uid = 0
            info.gid = 0
            info.uname = "root"
            info.gname = "root"
            pack.addfile(info, io.BytesIO(data))


def verify_archive(
    archive_path: Path,
    version: str,
    profile: dict[str, Any],
    spec: dict[str, Any],
    *,
    run_verilator: bool = True,
) -> dict[str, Any]:
    top = spec["top"]
    prefix = f"ditdah-a1-{version}-{profile['name']}"
    extracted_files: dict[str, bytes] = {}
    seen: set[str] = set()
    with tarfile.open(archive_path, mode="r:gz") as pack:
        members = pack.getmembers()
        if not members:
            raise ValueError(f"Archive {archive_path.name} is empty")
        names = [member.name for member in members]
        if names != sorted(names):
            raise ValueError(f"Archive {archive_path.name} members are not sorted")
        for member in members:
            if not member.isfile() or member.issym() or member.islnk():
                raise ValueError(f"Archive {archive_path.name} contains non-regular member: {member.name}")
            if member.name in seen:
                raise ValueError(f"Archive {archive_path.name} contains duplicate member: {member.name}")
            seen.add(member.name)
            if not member.name.startswith(prefix + "/"):
                raise ValueError(f"Archive member outside {prefix}/: {member.name}")
            if (
                member.mode != 0o644
                or member.mtime != 0
                or member.uid != 0
                or member.gid != 0
                or member.uname != "root"
                or member.gname != "root"
            ):
                raise ValueError(f"Non-deterministic tar metadata on {member.name}")
            rel = member.name[len(prefix) + 1 :]
            validate_rel_path(rel)
            handle = pack.extractfile(member)
            if handle is None:
                raise ValueError(f"Could not read archive member: {member.name}")
            extracted_files[rel] = handle.read()

    audit_staged_files(extracted_files, top)
    cfg_doc = json.loads(extracted_files["ditdah_a1_config.json"].decode("utf-8"))
    validate_profile_manifest(profile, cfg_doc, spec)
    fpga_manifest = json.loads(extracted_files["fpga_memory_manifest.json"].decode("utf-8"))
    manifest = json.loads(extracted_files["manifest.json"].decode("utf-8"))
    if manifest.get("version") != version or manifest.get("profile") != profile["name"] or manifest.get("top") != top:
        raise ValueError(f"Archive manifest metadata mismatch in {archive_path.name}")
    source_commit = manifest.get("sourceCommit")
    if not isinstance(source_commit, str) or not SHA40_RE.fullmatch(source_commit):
        raise ValueError(f"Archive manifest sourceCommit invalid in {archive_path.name}")
    if (
        manifest.get("parameters") != cfg_doc.get("parameters")
        or manifest.get("implementation") != cfg_doc.get("implementation")
    ):
        raise ValueError(f"Archive manifest config parity mismatch in {archive_path.name}")
    contract = manifest.get("storageArrayContract")
    expected_modules = [item["file"] for item in fpga_manifest.get("replaced", ())]
    if (
        not isinstance(contract, dict)
        or contract.get("replacedCount") != fpga_manifest.get("replacedCount")
        or contract.get("replacedModules") != expected_modules
    ):
        raise ValueError(f"Archive manifest storageArrayContract mismatch in {archive_path.name}")
    sv_files = sorted(name for name in extracted_files if name.endswith(".sv"))
    expected_rtl_hashes = {name: digest(extracted_files[name]) for name in sv_files}
    if manifest.get("rtlHashes") != expected_rtl_hashes:
        raise ValueError(f"Archive rtlHashes mismatch in {archive_path.name}")

    if run_verilator:
        with tempfile.TemporaryDirectory(prefix=f"ditdah-a1-verify-{profile['name']}-", dir=scratch_dir()) as td:
            extract_root = Path(td) / prefix
            for rel, data in extracted_files.items():
                dest = extract_root / rel
                dest.parent.mkdir(parents=True, exist_ok=True)
                dest.write_bytes(data)
            cmd = ["verilator", "--lint-only", "--top-module", top]
            if "DitDahA1FloatLibrary.sv" in sv_files:
                if not HARDFLOAT_WAIVER.is_file():
                    raise FileNotFoundError(f"Missing HardFloat lint waiver: {HARDFLOAT_WAIVER}")
                cmd.append(str(HARDFLOAT_WAIVER))
            cmd.extend(["-f", "filelist.f"])
            proc = subprocess.run(cmd, cwd=extract_root, capture_output=True, text=True)
            combined = (proc.stdout or "") + (proc.stderr or "")
            if proc.returncode != 0 or "%Warning-" in combined or "%Error" in combined:
                raise RuntimeError(
                    f"Extracted Verilator lint failed for {profile['name']} (rc={proc.returncode}):\n{combined}"
                )
    return manifest


def build_profile(
    output: Path,
    version: str,
    profile: dict[str, Any],
    spec: dict[str, Any],
    commit: str,
) -> Path:
    top = spec["top"]
    name = profile["name"]
    archive_path = output / archive_name(version, name)
    if archive_path.exists():
        raise FileExistsError(f"Release archive already exists: {archive_path}")

    env = dict(os.environ, DITDAH_CACHE_DISABLE="1")
    with tempfile.TemporaryDirectory(prefix=f"ditdah-a1-rel-{name}-", dir=scratch_dir()) as td:
        work = Path(td)
        input_cfg = work / "input.json"
        checked_cfg = work / "checked.json"
        raw_rtl = work / "raw_rtl"
        fpga_rtl = work / "fpga_rtl"
        input_cfg.write_text(json.dumps(profile["config"], indent=2) + "\n", encoding="utf-8")

        subprocess.run(
            ["configure-ditdah-a1", "--rtl", "--config", str(input_cfg), "--output", str(checked_cfg)],
            cwd=ROOT,
            env=env,
            check=True,
        )
        checked_doc = json.loads(checked_cfg.read_text(encoding="utf-8"))
        validate_profile_manifest(profile, checked_doc, spec)

        subprocess.run(
            [
                sys.executable,
                str(ROOT / "scripts" / "build_rtl.py"),
                "--top",
                top,
                "--config",
                str(input_cfg),
                "--no-trace",
                "--no-formal-layers",
                "--output",
                str(raw_rtl),
            ],
            cwd=ROOT,
            env=env,
            check=True,
        )

        subprocess.run(
            [
                sys.executable,
                str(ROOT / "scripts" / "replace_memories_fpga.py"),
                "--input",
                str(raw_rtl),
                "--output",
                str(fpga_rtl),
            ],
            cwd=ROOT,
            env=env,
            check=True,
        )

        fl_entries = (fpga_rtl / "filelist.f").read_text(encoding="utf-8").splitlines()
        cfg_doc = json.loads((fpga_rtl / "ditdah_a1_config.json").read_text(encoding="utf-8"))
        validate_profile_manifest(profile, cfg_doc, spec)
        fpga_manifest = json.loads((fpga_rtl / "fpga_memory_manifest.json").read_text(encoding="utf-8"))
        fpga_manifest.pop("inputDir", None)

        files: dict[str, bytes] = {}
        rtl_hashes: dict[str, str] = {}
        for entry in fl_entries:
            data = (fpga_rtl / entry).read_bytes()
            files[entry] = data
            rtl_hashes[entry] = digest(data)

        files["filelist.f"] = ("\n".join(fl_entries) + "\n").encode("utf-8")
        files["ditdah_a1_config.json"] = (json.dumps(cfg_doc, indent=2) + "\n").encode("utf-8")
        files["fpga_memory_manifest.json"] = (
            json.dumps(fpga_manifest, indent=2, sort_keys=True) + "\n"
        ).encode("utf-8")
        files["LICENSE"] = (ROOT / "LICENSE").read_bytes()
        if "DitDahA1FloatLibrary.sv" in fl_entries:
            files["LICENSES/BSD-3-Clause.txt"] = (ROOT / "LICENSES" / "BSD-3-Clause.txt").read_bytes()

        manifest = {
            "version": version,
            "sourceCommit": commit,
            "profile": name,
            "description": profile["description"],
            "top": top,
            "parameters": cfg_doc["parameters"],
            "implementation": cfg_doc["implementation"],
            "rtlHashes": rtl_hashes,
            "sourceHashes": cfg_doc["sourceHashes"],
            "firtoolVersion": cfg_doc["firtoolVersion"],
            "storageArrayContract": {
                "fpga": (
                    "Included SystemVerilog replaces CIRCT behavioral StorageArray modules with "
                    "READ_FIRST FPGA-safe wrappers tracked in fpga_memory_manifest.json."
                ),
                "asic": (
                    "ASIC synthesis flows must replace every StorageArray listed in "
                    "fpga_memory_manifest.json with matching-port foundry SRAM wrappers."
                ),
                "replacedCount": fpga_manifest["replacedCount"],
                "replacedModules": [item["file"] for item in fpga_manifest["replaced"]],
            },
        }
        files["manifest.json"] = (json.dumps(manifest, indent=2, sort_keys=True) + "\n").encode("utf-8")

        audit_staged_files(files, top)
        output.mkdir(parents=True, exist_ok=True)
        write_deterministic_tar(archive_path, f"ditdah-a1-{version}-{name}", files)

    verify_archive(archive_path, version, profile, spec, run_verilator=True)
    return archive_path


def build_release(
    output: Path,
    version: str,
    profile_filter: str | None = None,
    *,
    allow_dirty: bool = False,
) -> list[Path]:
    spec = load_profiles()
    commit = subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=ROOT, text=True).strip()
    if not allow_dirty and subprocess.check_output(
        ["git", "status", "--porcelain", "--untracked-files=no"], cwd=ROOT
    ):
        raise ValueError("Release build requires a clean checkout")

    if profile_filter is not None:
        selected = [p for p in spec["profiles"] if p["name"] == profile_filter]
        if not selected:
            raise ValueError(f"Unknown release profile: {profile_filter}")
    else:
        output.mkdir(parents=True, exist_ok=True)
        if any(output.iterdir()):
            raise ValueError("Release output directory must be empty when building all profiles")
        selected = list(spec["profiles"])

    built: list[Path] = []
    for profile in selected:
        path = build_profile(output, version, profile, spec, commit)
        built.append(path)
        print(f"Built and verified {path.name} ({digest(path.read_bytes())})", flush=True)
    return built


def finalize_release(directory: Path, version: str) -> dict[str, str]:
    spec = load_profiles()
    names = asset_names(version, spec)
    archives = names[:-1]
    entries = {path.name: path for path in directory.iterdir()}
    unexpected = set(entries) - set(names)
    if unexpected:
        raise ValueError(f"Unexpected files in release directory: {sorted(unexpected)}")
    missing = [name for name in archives if name not in entries]
    if missing:
        raise ValueError(f"Missing release archives: {missing}")
    for name in archives:
        path = entries[name]
        if path.is_symlink() or not path.is_file():
            raise ValueError(f"Release archive must be a regular file: {name}")
    seen_digests: dict[str, str] = {}
    for name in archives:
        sha = digest((directory / name).read_bytes())
        if sha in seen_digests:
            raise ValueError(f"Duplicate archive contents between {seen_digests[sha]} and {name}")
        seen_digests[sha] = name
    (directory / "SHA256SUMS").write_text(checksums(directory, archives), encoding="utf-8")
    digests = asset_digests(directory, version, spec)
    print(f"Finalized {len(archives)} release archives and SHA256SUMS for {version}", flush=True)
    return digests


def release_notes(version: str, spec: dict[str, Any] | None = None) -> str:
    loaded = load_profiles() if spec is None else spec
    rows = []
    for profile in loaded["profiles"]:
        fname = archive_name(version, profile["name"])
        harts = profile["config"]["hartCount"]
        rows.append(f"| `{fname}` | {harts} | {profile['description']} |")
    table = "\n".join(rows)
    return (
        "Synthesizable SystemVerilog (`.sv`) release archives for DitDah-A1 (`DitDahA1` top module).\n"
        "All six non-minimal profiles implement the full RVA23S64 mandatory ISA set with Sv39/Sv48/Sv39x4/Sv48x4/Svade translation, "
        "with trace, formal layers, hardware trace, and ECC fault injection disabled.\n\n"
        "| Download | Harts | Scenario |\n"
        "| --- | ---: | --- |\n"
        f"{table}\n\n"
        "**StorageArray replacement contract:** Each archive replaces CIRCT behavioral `StorageArray` modules with "
        "FPGA-safe `READ_FIRST` wrappers listed in `fpga_memory_manifest.json`. "
        "For ASIC synthesis, replace every listed `StorageArray` module with matching-port foundry SRAM compiler wrappers.\n\n"
        "Each archive contains `filelist.f`, `ditdah_a1_config.json`, `fpga_memory_manifest.json`, `manifest.json`, and MIT `LICENSE` "
        "(plus `LICENSES/BSD-3-Clause.txt` when `DitDahA1FloatLibrary.sv` is included).\n"
        "Download `SHA256SUMS` alongside the archives and run `sha256sum -c SHA256SUMS` to verify downloads.\n"
    )


def gh_json(*args: str) -> Any:
    return json.loads(subprocess.check_output(["gh", "api", *args]))


def require_tag(repo: str, version: str, tag_object: str) -> None:
    ref = gh_json(f"repos/{repo}/git/ref/tags/{version}")["object"]
    if ref["type"] != "tag" or ref["sha"] != tag_object:
        raise ValueError("Remote tag differs from the verified tag")


def find_release(repo: str, version: str) -> dict[str, Any] | None:
    pages = gh_json(f"repos/{repo}/releases", "--paginate", "--slurp")
    return next((rel for page in pages for rel in page if rel["tag_name"] == version), None)


def release_assets(repo: str, release_id: int) -> dict[str, str]:
    pages = gh_json(f"repos/{repo}/releases/{release_id}/assets", "--paginate", "--slurp")
    assets: dict[str, str] = {}
    for page in pages:
        for asset in page:
            name = asset["name"]
            val = asset.get("digest")
            if name in assets or asset.get("state") != "uploaded" or not isinstance(val, str) or not val.startswith("sha256:"):
                raise ValueError(f"Incomplete or duplicate release asset: {name}")
            assets[name] = val
    return assets


def publish(directory: Path, version: str, repo: str, tag_object: str) -> None:
    spec = load_profiles()
    expected = asset_digests(directory, version, spec)
    title = f"DitDah-A1 {version}"
    notes = release_notes(version, spec)

    require_tag(repo, version, tag_object)
    release = find_release(repo, version)
    if release is None:
        subprocess.run(
            [
                "gh", "release", "create", version,
                "--repo", repo,
                "--verify-tag",
                "--draft",
                "--title", title,
                "--notes", notes,
            ],
            check=True,
        )
        for delay in (0, 1, 2, 4, 8):
            if delay:
                time.sleep(delay)
            release = find_release(repo, version)
            if release is not None:
                break
    if release is None:
        raise RuntimeError(f"Release draft {version} is absent from the release list")
    if (
        release.get("name") != title
        or not isinstance(release.get("body"), str)
        or release["body"].rstrip() != notes.rstrip()
    ):
        raise ValueError("GitHub Release title or notes differ from the prepared text")

    assets = release_assets(repo, release["id"])
    if any(expected.get(name) != value for name, value in assets.items()):
        raise ValueError("GitHub Release contains unexpected files or digests")

    missing = expected.keys() - assets.keys()
    if missing and release["draft"]:
        subprocess.run(
            [
                "gh", "release", "upload", version,
                "--repo", repo,
                *(str(directory / name) for name in sorted(missing)),
            ],
            check=True,
        )
        assets = release_assets(repo, release["id"])

    if assets != expected:
        raise ValueError("GitHub Release asset verification failed")

    if release["draft"]:
        require_tag(repo, version, tag_object)
        published = gh_json(
            f"repos/{repo}/releases/{release['id']}",
            "--method", "PATCH",
            "-f", f"tag_name={version}",
            "-F", "draft=false",
        )
        if published.get("draft") or published.get("tag_name") != version:
            raise ValueError("GitHub did not confirm publication of the verified release")
    print(f"Verified release assets for {repo} {version}")


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    commands = parser.add_subparsers(dest="command", required=True)

    p_build = commands.add_parser("build")
    p_build.add_argument("--version", required=True)
    p_build.add_argument("--directory", type=Path, required=True)
    p_build.add_argument("--profile", default=None)
    p_build.add_argument("--allow-dirty", action="store_true")

    p_finalize = commands.add_parser("finalize")
    p_finalize.add_argument("--version", required=True)
    p_finalize.add_argument("--directory", type=Path, required=True)

    p_publish = commands.add_parser("publish")
    p_publish.add_argument("--version", required=True)
    p_publish.add_argument("--directory", type=Path, required=True)
    p_publish.add_argument("--repo", required=True)
    p_publish.add_argument("--tag-object", required=True)

    args = parser.parse_args()
    if not VERSION_RE.fullmatch(args.version):
        parser.error("version must have the form vMAJOR.MINOR.PATCH")

    if args.command == "build":
        build_release(args.directory, args.version, args.profile, allow_dirty=args.allow_dirty)
    elif args.command == "finalize":
        finalize_release(args.directory, args.version)
    else:
        if not SHA40_RE.fullmatch(args.tag_object):
            parser.error("tag object must be a full 40-character object ID")
        publish(args.directory, args.version, args.repo, args.tag_object)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
