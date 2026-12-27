# SPDX-FileCopyrightText: 2026 Huang Rui <vowstar@gmail.com>
# SPDX-License-Identifier: MIT

"""Unit tests for DitDah-A1 release packaging, audits, and publication."""

from __future__ import annotations

import gzip
import io
import json
from pathlib import Path
import re
import sys
import tarfile
import tempfile
import unittest
from unittest.mock import patch

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "scripts"))
import release  # noqa: E402


EXPECTED_PROFILES = (
    "minimal",
    "embedded-linux",
    "quad-linux",
    "edge-ai",
    "noc-cluster",
    "accel-host",
    "full",
)


def make_valid_staged_files(
    *,
    profile: dict,
    spec: dict,
    version: str = "v0.1.0",
) -> dict[str, bytes]:
    top_sv = (
        "module DitDahA1(\n"
        "  input clock_clock,\n"
        "  input reset_reset,\n"
        "  output status_busy\n"
        ");\n"
        "  assign status_busy = 1'b0;\n"
        "endmodule\n"
    ).encode("utf-8")
    sv_files = {"DitDahA1.sv": top_sv}
    fl_entries = sorted(sv_files)
    params = dict(profile["config"])
    impl = {
        "translation": profile["expectTranslation"],
        "extensions": list(spec["rva23MandatoryExtensions"]) if profile["expectRva23"] else ["I", "M", "A"],
        "privilege": "MSU" if profile["expectRva23"] else "M",
        "enableMisaligned": bool(profile["expectRva23"]),
        "enableVector": bool(profile["expectRva23"]),
        "issueWidth": 3 if profile["expectRva23"] else 1,
    }
    cfg_doc = {
        "top": "DitDahA1",
        "parameters": params,
        "implementation": impl,
        "sourceHashes": {"ditdah_a1/src/DitDahA1.scala": "a" * 64},
        "firtoolVersion": "firtool 1.154.0",
    }
    fpga_manifest = {
        "totalFiles": len(fl_entries),
        "replacedCount": 0,
        "shallowLimit": 32,
        "l2L3Style": "block",
        "replaced": [],
    }
    rtl_hashes = {name: release.digest(data) for name, data in sv_files.items()}
    manifest = {
        "version": version,
        "sourceCommit": "1" * 40,
        "profile": profile["name"],
        "description": profile["description"],
        "top": "DitDahA1",
        "parameters": params,
        "implementation": impl,
        "rtlHashes": rtl_hashes,
        "sourceHashes": cfg_doc["sourceHashes"],
        "firtoolVersion": cfg_doc["firtoolVersion"],
        "storageArrayContract": {"replacedCount": 0, "replacedModules": []},
    }
    files: dict[str, bytes] = dict(sv_files)
    files["filelist.f"] = ("\n".join(fl_entries) + "\n").encode("utf-8")
    files["ditdah_a1_config.json"] = (json.dumps(cfg_doc, indent=2) + "\n").encode("utf-8")
    files["fpga_memory_manifest.json"] = (json.dumps(fpga_manifest, indent=2, sort_keys=True) + "\n").encode("utf-8")
    files["manifest.json"] = (json.dumps(manifest, indent=2, sort_keys=True) + "\n").encode("utf-8")
    files["LICENSE"] = (ROOT / "LICENSE").read_bytes()
    return files


class ProfileSpecTests(unittest.TestCase):
    def setUp(self) -> None:
        self.spec = release.load_profiles()

    def test_exact_seven_profiles_and_eight_assets(self) -> None:
        self.assertEqual(release.profile_names(self.spec), EXPECTED_PROFILES)
        expected_assets = tuple(f"ditdah-a1-v0.1.0-{name}.tar.gz" for name in EXPECTED_PROFILES) + ("SHA256SUMS",)
        self.assertEqual(release.asset_names("v0.1.0", self.spec), expected_assets)
        self.assertEqual(len(expected_assets), 8)

    def test_all_profiles_disable_trace_formal_and_fault_injection(self) -> None:
        for profile in self.spec["profiles"]:
            cfg = profile["config"]
            for key in ("enableTrace", "enableFormalLayers", "enableHwTrace", "enableCacheEcc"):
                self.assertIs(cfg.get(key), False, f"{profile['name']} must disable {key}")
            self.assertEqual(cfg.get("reriRecords"), 0, f"{profile['name']} must set reriRecords=0")

    def test_six_non_minimal_profiles_declare_rva23_and_sv48(self) -> None:
        self.assertEqual(len(self.spec["rva23MandatoryExtensions"]), 42)
        self.assertEqual(self.spec["rva23Translation"], "Sv39/Sv48/Sv39x4/Sv48x4/Svade")
        for profile in self.spec["profiles"]:
            if profile["name"] == "minimal":
                self.assertFalse(profile["expectRva23"])
                self.assertEqual(profile["expectTranslation"], "Bare")
            else:
                self.assertTrue(profile["expectRva23"], profile["name"])
                self.assertEqual(profile["expectTranslation"], "Sv39/Sv48/Sv39x4/Sv48x4/Svade")
                self.assertEqual(profile["config"]["virtualAddressBits"], 48)
                self.assertTrue(profile["config"]["enableVector"])
                self.assertTrue(profile["config"]["enableHypervisorMode"])

    def test_validate_profile_manifest_enforces_rva23_and_security(self) -> None:
        prof = next(p for p in self.spec["profiles"] if p["name"] == "quad-linux")
        base_doc = {
            "parameters": dict(prof["config"]),
            "implementation": {
                "translation": "Sv39/Sv48/Sv39x4/Sv48x4/Svade",
                "extensions": list(self.spec["rva23MandatoryExtensions"]),
                "privilege": "MSU",
                "enableMisaligned": True,
                "enableVector": True,
                "issueWidth": 3,
            },
        }
        release.validate_profile_manifest(prof, base_doc, self.spec)

        missing_ext = json.loads(json.dumps(base_doc))
        missing_ext["implementation"]["extensions"].remove("Zvbb")
        with self.assertRaisesRegex(ValueError, "mandatory RVA23S64"):
            release.validate_profile_manifest(prof, missing_ext, self.spec)

        wrong_sv = json.loads(json.dumps(base_doc))
        wrong_sv["implementation"]["translation"] = "Sv39/Svade"
        with self.assertRaisesRegex(ValueError, "translation mismatch"):
            release.validate_profile_manifest(prof, wrong_sv, self.spec)

        trace_on = json.loads(json.dumps(base_doc))
        trace_on["parameters"]["enableHwTrace"] = True
        with self.assertRaisesRegex(ValueError, "enableHwTrace"):
            release.validate_profile_manifest(prof, trace_on, self.spec)


class AuditAndArchiveTests(unittest.TestCase):
    def setUp(self) -> None:
        self.spec = release.load_profiles()
        self.minimal = next(p for p in self.spec["profiles"] if p["name"] == "minimal")
        self.linux = next(p for p in self.spec["profiles"] if p["name"] == "embedded-linux")

    def test_valid_staged_files_pass(self) -> None:
        files = make_valid_staged_files(profile=self.minimal, spec=self.spec)
        release.audit_staged_files(files, "DitDahA1")
        linux_files = make_valid_staged_files(profile=self.linux, spec=self.spec)
        release.audit_staged_files(linux_files, "DitDahA1")

    def test_legacy_float_library_and_bsd_rejected(self) -> None:
        for bad_name in ("DitDahA1FloatLibrary.sv", "ieee754_stub.sv", "LICENSES/BSD-3-Clause.txt"):
            files = make_valid_staged_files(profile=self.linux, spec=self.spec)
            files[bad_name] = b"module Legacy; endmodule\n"
            with self.subTest(bad_name=bad_name):
                with self.assertRaisesRegex(ValueError, "legacy floating-point or BSD"):
                    release.audit_staged_files(files, "DitDahA1")
        for token in ("DitDahA1FloatLibrary", "rtl/ieee754", "BSD-3-Clause"):
            files = make_valid_staged_files(profile=self.linux, spec=self.spec)
            files["DitDahA1.sv"] = files["DitDahA1.sv"] + f"// {token}\n".encode("utf-8")
            with self.subTest(token=token):
                with self.assertRaisesRegex(ValueError, "legacy floating-point or BSD"):
                    release.audit_staged_files(files, "DitDahA1")

    def test_private_path_leaks_rejected(self) -> None:
        for token in ("/home/dev/proj", "/Users/dev/proj", "/tmp/x", "/var/tmp/x", "/nix/store/abc", "/github/workspace/a", "@[foo.scala:1]"):
            files = make_valid_staged_files(profile=self.minimal, spec=self.spec)
            files["DitDahA1.sv"] = files["DitDahA1.sv"] + f"// {token}\n".encode("utf-8")
            with self.subTest(token=token):
                with self.assertRaisesRegex(ValueError, "Private path"):
                    release.audit_staged_files(files, "DitDahA1")

    def test_fpga_manifest_input_dir_rejected(self) -> None:
        files = make_valid_staged_files(profile=self.minimal, spec=self.spec)
        mf = json.loads(files["fpga_memory_manifest.json"].decode("utf-8"))
        mf["inputDir"] = "relative/path"
        files["fpga_memory_manifest.json"] = json.dumps(mf).encode("utf-8")
        with self.assertRaisesRegex(ValueError, "inputDir"):
            release.audit_staged_files(files, "DitDahA1")

    def test_raw_storage_array_rejected(self) -> None:
        samples = [
            "assign R0_data = _R0_en_d0 ? Memory[_R0_addr_d0] : 64'bx;\n",
            "assign x = 8'bx;\n",
            "  reg [63:0] Memory[0:31];\n",
        ]
        for snippet in samples:
            files = make_valid_staged_files(profile=self.minimal, spec=self.spec)
            files["DitDahA1.sv"] = files["DitDahA1.sv"].replace(b"endmodule", snippet.encode("utf-8") + b"endmodule")
            with self.subTest(snippet=snippet.strip()):
                with self.assertRaisesRegex(ValueError, "StorageArray"):
                    release.audit_staged_files(files, "DitDahA1")

    def test_sva_bind_and_dv_filenames_rejected(self) -> None:
        for directive in ("assert property (1);", "assume property (1);", "cover property (1);", "bind DitDahA1 Foo u();"):
            files = make_valid_staged_files(profile=self.minimal, spec=self.spec)
            files["DitDahA1.sv"] = files["DitDahA1.sv"].replace(b"endmodule", f"  {directive}\nendmodule".encode("utf-8"))
            with self.subTest(directive=directive):
                with self.assertRaisesRegex(ValueError, "SVA or bind"):
                    release.audit_staged_files(files, "DitDahA1")
        for bad_name in ("DitDahA1_DV.sv", "DitDahA1_Formal.sv", "layers-DitDahA1-Verification.sv", "ref_DitDahA1.sv", "build-timing.json"):
            files = make_valid_staged_files(profile=self.minimal, spec=self.spec)
            files[bad_name] = b"module Bad; endmodule\n"
            with self.subTest(bad_name=bad_name):
                with self.assertRaisesRegex(ValueError, "Forbidden DV/formal/timing"):
                    release.audit_staged_files(files, "DitDahA1")

    def test_trace_and_fault_injection_ports_rejected(self) -> None:
        for port in ("trace_valid", "hwTrace_valid", "rvfi_valid", "eccInject_flipMask"):
            files = make_valid_staged_files(profile=self.minimal, spec=self.spec)
            files["DitDahA1.sv"] = files["DitDahA1.sv"].replace(
                b"output status_busy", f"output status_busy,\n  output {port}".encode("utf-8")
            )
            with self.subTest(port=port):
                with self.assertRaisesRegex(ValueError, "Forbidden trace or fault-injection port"):
                    release.audit_staged_files(files, "DitDahA1")

    def test_top_module_header_fail_closed(self) -> None:
        files = make_valid_staged_files(profile=self.minimal, spec=self.spec)
        files["DitDahA1.sv"] = b"module OtherTop(input clk); endmodule\n"
        with self.assertRaisesRegex(ValueError, "declaration missing"):
            release.audit_staged_files(files, "DitDahA1")

        files["DitDahA1.sv"] = b"module DitDahA1(\n  input clk\n"
        with self.assertRaisesRegex(ValueError, "Unbalanced parentheses"):
            release.audit_staged_files(files, "DitDahA1")

        files["DitDahA1.sv"] = b"module DitDahA1(input clk)\n  assign a = 1'b0;\nendmodule\n"
        with self.assertRaisesRegex(ValueError, "missing terminating"):
            release.audit_staged_files(files, "DitDahA1")

        files["DitDahA1.sv"] = (
            b"module DitDahA1 #(parameter W = (1 << 3)) (\n"
            b"  input clock_clock,\n"
            b"  output trace_valid\n"
            b") ;\nendmodule\n"
        )
        with self.assertRaisesRegex(ValueError, "Forbidden trace or fault-injection port"):
            release.audit_staged_files(files, "DitDahA1")

    def test_non_canonical_paths_and_non_sv_allowlist_rejected(self) -> None:
        for bad_rel in ("./DitDahA1.sv", "sub//LICENSE", "sub/./foo.txt"):
            files = make_valid_staged_files(profile=self.minimal, spec=self.spec)
            files[bad_rel] = b"x"
            with self.subTest(bad_rel=bad_rel):
                with self.assertRaisesRegex(ValueError, "non-canonical"):
                    release.audit_staged_files(files, "DitDahA1")

        files = make_valid_staged_files(profile=self.minimal, spec=self.spec)
        files["notes.txt"] = b"unexpected\n"
        with self.assertRaisesRegex(ValueError, "Unexpected non-SV release files"):
            release.audit_staged_files(files, "DitDahA1")

        files = make_valid_staged_files(profile=self.minimal, spec=self.spec)
        files["filelist.f"] = b"DitDahA1.sv"
        with self.assertRaisesRegex(ValueError, "newline-terminated"):
            release.audit_staged_files(files, "DitDahA1")

    def test_deterministic_tar_and_archive_verification(self) -> None:
        files = make_valid_staged_files(profile=self.minimal, spec=self.spec)
        with tempfile.TemporaryDirectory() as td:
            p1 = Path(td) / "a.tar.gz"
            p2 = Path(td) / "b.tar.gz"
            release.write_deterministic_tar(p1, "ditdah-a1-v0.1.0-minimal", files)
            release.write_deterministic_tar(p2, "ditdah-a1-v0.1.0-minimal", dict(reversed(list(files.items()))))
            self.assertEqual(p1.read_bytes(), p2.read_bytes())
            manifest = release.verify_archive(p1, "v0.1.0", self.minimal, self.spec, run_verilator=False)
            self.assertEqual(manifest["profile"], "minimal")

            bad = Path(td) / "sym.tar.gz"
            with bad.open("wb") as stream, gzip.GzipFile(fileobj=stream, filename="", mode="wb", mtime=0) as gz:
                with tarfile.open(fileobj=gz, mode="w", format=tarfile.USTAR_FORMAT) as pack:
                    sym = tarfile.TarInfo("ditdah-a1-v0.1.0-minimal/link")
                    sym.type = tarfile.SYMTYPE
                    sym.linkname = "/etc/passwd"
                    pack.addfile(sym)
            with self.assertRaisesRegex(ValueError, "non-regular member"):
                release.verify_archive(bad, "v0.1.0", self.minimal, self.spec, run_verilator=False)

            for idx, bad_member in enumerate(("ditdah-a1-v0.1.0-minimal/./DitDahA1.sv", "ditdah-a1-v0.1.0-minimal//DitDahA1.sv")):
                bad_path = Path(td) / f"noncanon-{idx}.tar.gz"
                with bad_path.open("wb") as stream, gzip.GzipFile(fileobj=stream, filename="", mode="wb", mtime=0) as gz:
                    with tarfile.open(fileobj=gz, mode="w", format=tarfile.USTAR_FORMAT) as pack:
                        info = tarfile.TarInfo(bad_member)
                        data = b"module DitDahA1(input clk); endmodule\n"
                        info.size = len(data)
                        info.mode = 0o644
                        info.mtime = 0
                        info.uid = 0
                        info.gid = 0
                        info.uname = "root"
                        info.gname = "root"
                        pack.addfile(info, io.BytesIO(data))
                with self.subTest(bad_member=bad_member):
                    with self.assertRaisesRegex(ValueError, "non-canonical"):
                        release.verify_archive(bad_path, "v0.1.0", self.minimal, self.spec, run_verilator=False)

            bad_mode = Path(td) / "badmode.tar.gz"
            with bad_mode.open("wb") as stream, gzip.GzipFile(fileobj=stream, filename="", mode="wb", mtime=0) as gz:
                with tarfile.open(fileobj=gz, mode="w", format=tarfile.USTAR_FORMAT) as pack:
                    for rel_name in sorted(files):
                        data = files[rel_name]
                        info = tarfile.TarInfo(f"ditdah-a1-v0.1.0-minimal/{rel_name}")
                        info.size = len(data)
                        info.mode = 0o755 if rel_name == "LICENSE" else 0o644
                        info.mtime = 0
                        info.uid = 0
                        info.gid = 0
                        info.uname = "root"
                        info.gname = "root"
                        pack.addfile(info, io.BytesIO(data))
            with self.assertRaisesRegex(ValueError, "Non-deterministic tar metadata"):
                release.verify_archive(bad_mode, "v0.1.0", self.minimal, self.spec, run_verilator=False)

            bad_commit_files = dict(files)
            mf = json.loads(bad_commit_files["manifest.json"].decode("utf-8"))
            mf["sourceCommit"] = "not-a-sha"
            bad_commit_files["manifest.json"] = (json.dumps(mf, indent=2, sort_keys=True) + "\n").encode("utf-8")
            bad_commit_tar = Path(td) / "badcommit.tar.gz"
            release.write_deterministic_tar(bad_commit_tar, "ditdah-a1-v0.1.0-minimal", bad_commit_files)
            with self.assertRaisesRegex(ValueError, "sourceCommit invalid"):
                release.verify_archive(bad_commit_tar, "v0.1.0", self.minimal, self.spec, run_verilator=False)

            bad_contract_files = dict(files)
            mf = json.loads(bad_contract_files["manifest.json"].decode("utf-8"))
            mf["storageArrayContract"] = {"replacedCount": 99, "replacedModules": []}
            bad_contract_files["manifest.json"] = (json.dumps(mf, indent=2, sort_keys=True) + "\n").encode("utf-8")
            bad_contract_tar = Path(td) / "badcontract.tar.gz"
            release.write_deterministic_tar(bad_contract_tar, "ditdah-a1-v0.1.0-minimal", bad_contract_files)
            with self.assertRaisesRegex(ValueError, "storageArrayContract mismatch"):
                release.verify_archive(bad_contract_tar, "v0.1.0", self.minimal, self.spec, run_verilator=False)


class FinalizeAndPublishTests(unittest.TestCase):
    def setUp(self) -> None:
        scratch = tempfile.TemporaryDirectory()
        self.addCleanup(scratch.cleanup)
        self.directory = Path(scratch.name)
        self.version = "v0.1.0"
        self.spec = release.load_profiles()
        self.names = release.asset_names(self.version, self.spec)
        for name in self.names[:-1]:
            (self.directory / name).write_text(f"Fixture archive for {name}\n", encoding="utf-8")
        release.finalize_release(self.directory, self.version)
        self.repo = "example/ditdah-a1"
        self.tag = "1" * 40

    def test_finalize_rejects_missing_or_duplicate_archives(self) -> None:
        (self.directory / self.names[0]).unlink()
        with self.assertRaisesRegex(ValueError, "Missing release archives"):
            release.finalize_release(self.directory, self.version)
        (self.directory / self.names[0]).write_bytes((self.directory / self.names[1]).read_bytes())
        with self.assertRaisesRegex(ValueError, "Duplicate archive contents"):
            release.finalize_release(self.directory, self.version)

    def test_checksum_file_must_cover_all_seven_archives(self) -> None:
        (self.directory / "SHA256SUMS").write_text(
            release.checksums(self.directory, self.names[:6]), encoding="utf-8"
        )
        with self.assertRaisesRegex(ValueError, "checksums"):
            release.asset_digests(self.directory, self.version, self.spec)

    def test_require_tag_checks_type_and_sha(self) -> None:
        with patch.object(release, "gh_json", return_value={"object": {"type": "tag", "sha": "2" * 40}}):
            with self.assertRaisesRegex(ValueError, "Remote tag differs"):
                release.require_tag(self.repo, self.version, self.tag)
        with patch.object(release, "gh_json", return_value={"object": {"type": "commit", "sha": self.tag}}):
            with self.assertRaisesRegex(ValueError, "Remote tag differs"):
                release.require_tag(self.repo, self.version, self.tag)

    def test_publish_draft_resume_and_tamper_detection(self) -> None:
        expected = release.asset_digests(self.directory, self.version, self.spec)
        draft = {"id": 42, "draft": True, "name": "DitDah-A1 v0.1.0", "body": ""}

        def command(args, *, check):
            if args[:3] == ["gh", "release", "create"]:
                draft["body"] = args[args.index("--notes") + 1]

        tampered = {**expected, "SHA256SUMS": "sha256:" + "0" * 64}
        with (
            patch.object(release, "require_tag") as tag,
            patch.object(release, "find_release", side_effect=[None, None, draft, draft]),
            patch.object(
                release,
                "release_assets",
                side_effect=[
                    {self.names[0]: expected[self.names[0]]},
                    expected,
                    {self.names[0]: expected[self.names[0]]},
                    tampered,
                ],
            ),
            patch.object(release.time, "sleep") as wait,
            patch.object(release, "gh_json", return_value={"draft": False, "tag_name": self.version}) as api,
            patch.object(release.subprocess, "run", side_effect=command) as run,
        ):
            release.publish(self.directory, self.version, self.repo, self.tag)
            self.assertEqual([call.args[0][2] for call in run.call_args_list], ["create", "upload"])
            uploaded = run.call_args_list[1].args[0][6:]
            self.assertCountEqual(uploaded, [str(self.directory / name) for name in self.names[1:]])
            wait.assert_called_once_with(1)
            self.assertEqual(tag.call_count, 2)
            api.assert_called_once_with(
                f"repos/{self.repo}/releases/42",
                "--method", "PATCH",
                "-f", f"tag_name={self.version}",
                "-F", "draft=false",
            )

            run.reset_mock()
            api.reset_mock()
            with self.assertRaisesRegex(ValueError, "asset verification failed"):
                release.publish(self.directory, self.version, self.repo, self.tag)
            self.assertEqual([call.args[0][2] for call in run.call_args_list], ["upload"])
            api.assert_not_called()

    def test_publish_rejects_null_draft_body_cleanly(self) -> None:
        draft_null_body = {"id": 43, "draft": True, "name": "DitDah-A1 v0.1.0", "body": None}
        with (
            patch.object(release, "require_tag"),
            patch.object(release, "find_release", return_value=draft_null_body),
        ):
            with self.assertRaisesRegex(ValueError, "title or notes differ"):
                release.publish(self.directory, self.version, self.repo, self.tag)


class WorkflowContractTests(unittest.TestCase):
    def test_release_workflow_pins_actions_and_profiles(self) -> None:
        workflow = (ROOT / ".github" / "workflows" / "release.yml").read_text(encoding="utf-8")
        uses = re.findall(r"uses:\s*([^\s#]+)", workflow)
        self.assertTrue(uses)
        for ref in uses:
            self.assertRegex(ref, r"^[^@]+@[0-9a-f]{40}$", f"Unpinned Action reference: {ref}")
        self.assertIn("7EFD3BB0CF1513009738D02CAD4E34A8385E3E52", workflow)
        self.assertIn("persist-credentials: false", workflow)
        for name in EXPECTED_PROFILES:
            self.assertIn(f"- {name}", workflow)


if __name__ == "__main__":
    unittest.main()
