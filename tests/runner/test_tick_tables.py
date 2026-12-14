#!/usr/bin/env python3
"""Fail-closed consumption of synthetic CI receipts; fixtures prove no claim."""
import copy
import hashlib
import importlib.util
import json
import re
import subprocess
import textwrap
import shutil
from pathlib import Path
import tempfile
import unittest
from unittest.mock import patch

spec = importlib.util.spec_from_file_location("tick_tables", Path(__file__).with_name("tick_tables.py"))
tick = importlib.util.module_from_spec(spec)
spec.loader.exec_module(tick)

from check_arm64_artifacts import IMAGE, LINKED_NAME, check as check_artifacts, model_image

REPOSITORY = Path(__file__).resolve().parents[2]


def digest(data):
    return hashlib.sha256(data).hexdigest()


class CommandLineTests(unittest.TestCase):
    def test_results_shell_and_receipt_routes(self):
        workflow = (REPOSITORY / ".github/workflows/ci.yml").read_text()
        step = workflow.split("      - name: Write the tick tables\n", 1)[1].split("\n      - ", 1)[0]
        script = textwrap.dedent(step.split("\n        run: |\n", 1)[1])
        subprocess.run(["bash", "-n"], input=script, text=True, check=True)
        # Each job must hand the CLI its own receipt, independently of the others.
        args = ["results", "build"]
        for name in ("hkdf-extract", "hkdf-expand", "sha512-final", "sha512-update"):
            job = name + ("-equal" if name.startswith("hkdf") else "")
            variable = job.upper().replace("-", "_") + "_PROOFS_RESULT"
            path = f"proof-downloads/{job}-proof-checks/checked-equal-{name}.json"
            start = f'if [ "${variable}" = success ] && [ -f {path} ]; then'
            self.assertEqual(script.count(start), 1)
            body = script.split(start, 1)[1].split("\nfi\n", 1)[0]
            routes = re.findall(r"^  args\+=\(([^\n]+)\)$", body, re.M)
            self.assertEqual(routes, [f"--{name}-equal-receipt {path}"])
            args.extend(routes[0].split())
        with patch.object(tick, "main", autospec=True) as write_tables:
            tick.cli(args)
        for option, path in zip(args[2::2], args[3::2]):
            field = option[2:].replace("-equal-receipt", "_receipt_path").replace("-", "_")
            self.assertEqual(write_tables.call_args.kwargs[field], path)

    def test_aead_uses_separate_equal_receipts(self):
        with patch.object(tick, "main", autospec=True) as write_tables:
            tick.cli(["results", "build", "--aead-decrypt-equal-receipt", "decrypt.json",
                      "--aead-encrypt-equal-receipt", "encrypt.json"])
        self.assertEqual(write_tables.call_args.kwargs["aead_decrypt_receipt_path"], "decrypt.json")
        self.assertEqual(write_tables.call_args.kwargs["aead_encrypt_receipt_path"], "encrypt.json")
        with self.assertRaises(SystemExit), patch("sys.stderr"):
            tick.cli(["results", "build", "--aead-equal-receipt", "legacy.json"])

    def test_bls_and_kzg_receipts_reach_their_named_parameters(self):
        with patch.object(tick, "main", autospec=True) as write_tables:
            tick.cli([
                "results", "build", "arm64.json",
                "--bls-g1-neg-equal-receipt", "g1-neg.json",
                "--bls-g1-double-equal-receipt", "g1-double.json",
                "--bls-fp-sqrt-equal-receipt", "fp-sqrt.json",
                "--bls-g2-neg-equal-receipt", "g2-neg.json",
                "--bls-fp-sub-equal-receipt", "fp-sub.json",
                "--kzg-fr-neg-equal-receipt", "fr-neg.json",
                "--modular-equal-receipt", "p256-mod-sub", "mod-sub.json",
            ])
        self.assertEqual(write_tables.call_args.args, ("results", "build"))
        for parameter, expected in {
            "receipt_path": "arm64.json",
            "bls_g1_neg_receipt_path": "g1-neg.json",
            "bls_g1_double_receipt_path": "g1-double.json",
            "bls_fp_sqrt_receipt_path": "fp-sqrt.json",
            "bls_g2_neg_receipt_path": "g2-neg.json",
            "bls_fp_sub_receipt_path": "fp-sub.json",
            "kzg_fr_neg_receipt_path": "fr-neg.json",
            "modular_receipts": [["p256-mod-sub", "mod-sub.json"]],
        }.items():
            with self.subTest(parameter=parameter):
                self.assertEqual(write_tables.call_args.kwargs[parameter], expected)


class Poly1305DependencyTests(unittest.TestCase):
    def test_mac_and_aead_require_all_three_leaf_receipts(self):
        leaves = ("poly1305_init", "poly1305_blocks", "poly1305_emit")
        functions = {
            "chacha": "crypto_chacha20_xor",
            "chacha_block": "crypto_chacha20_block",
            "poly1305": "crypto_poly1305_mac",
            "poly1305_init": "crypto_poly1305_init",
            "poly1305_blocks": "crypto_poly1305_blocks",
            "poly1305_emit": "crypto_poly1305_emit",
            "aead_decrypt": "crypto_chacha20_aead_decrypt",
            "aead_encrypt": "crypto_chacha20_aead_encrypt",
        }

        def check(path, build, root, *, sources=None, **selection):
            if path is None:
                return {}
            family, = selection
            self.assertEqual(path, family)
            return {"linux-arm64": {functions[family]}}

        for missing in (None, "aead_decrypt", "aead_encrypt", "chacha_block", "chacha", "poly1305", *leaves):
            with self.subTest(missing=missing), tempfile.TemporaryDirectory() as directory:
                doc = Path(directory) / "test.md"
                doc.write_text("## Results\n")
                paths = {f"{family}_receipt_path": family for family in functions if family != missing}
                with (patch.object(tick, "checked_hmac_equal", side_effect=check),
                      patch.object(tick, "documented", return_value=[(doc, [(functions["poly1305"], "L2")])]),
                      patch.object(tick, "callers", return_value={}),
                      patch.object(tick, "table", return_value="results") as render):
                    tick.main(directory, directory, **paths)
                claims = render.call_args.kwargs
                expected = {family: {"linux-arm64": {function}} for family, function in functions.items()}
                self.assertEqual(claims["poly1305_claims"], {} if missing in ("poly1305", *leaves) else expected["poly1305"])
                self.assertEqual(claims["chacha_claims"], {} if missing in ("chacha", "chacha_block") else expected["chacha"])
                self.assertEqual(claims["aead_decrypt_claims"], expected["aead_decrypt"] if missing in (None, "aead_encrypt") else {})
                self.assertEqual(claims["aead_encrypt_claims"],
                                 expected["aead_encrypt"] if missing in (None, "aead_decrypt") else {})
                for leaf in leaves:
                    expected = {} if missing == leaf else {"linux-arm64": {functions[leaf]}}
                    self.assertEqual(claims[f"{leaf}_claims"], expected)


class ReportingTests(unittest.TestCase):
    def test_direct_failure_wins_over_passing_caller_and_variant(self):
        with tempfile.TemporaryDirectory() as results:
            path = Path(results) / "results-linux-arm64.txt"
            path.write_text("FUNCTION helper PASS\nFUNCTION helper FAIL\nFUNCTION entry PASS\n")
            self.assertFalse(tick.tick("helper", "L0", "linux", "arm64", results,
                                       {"helper": {"entry"}}, {"entry": "L2"}))

    def test_l3_is_an_entry_and_needs_its_own_vectors(self):
        with tempfile.TemporaryDirectory() as results:
            path = Path(results) / "results-linux-arm64.txt"
            path.write_text("FUNCTION outer PASS\n")
            doc = Path(results) / "entry.md"
            doc.write_text("## Function `entry`\n- Role: L3.\n")
            with patch.object(tick.glob, "glob", return_value=[str(doc)]):
                roles = dict(tick.documented()[0][1])
            self.assertEqual(roles["entry"], "L3")
            roles["outer"] = "L2"
            graph = {"entry": {"outer"}, "helper": {"entry"}}
            self.assertFalse(tick.tick("entry", roles["entry"], "linux", "arm64", results, graph, roles))
            self.assertFalse(tick.tick("helper", "L0", "linux", "arm64", results, graph, roles))

    def test_linux_only_claim_does_not_cover_other_supported_targets(self):
        with tempfile.TemporaryDirectory() as results:
            for system in tick.OSES:
                (Path(results) / f"results-{system}-arm64.txt").write_text("FUNCTION unit PASS\n")
            table = tick.table("unit", "L2", results, {isa: {} for isa, _ in tick.ISAS}, {},
                               hmac_claims={"linux-arm64": {"unit"}})
            self.assertIn("| ARM64 | ✅ | ✅ | ✅ |  |", table)

    def test_heatmap_requires_unique_rows_and_every_proof_cell(self):
        spec = importlib.util.spec_from_file_location("heatmap", Path(__file__).with_name("heatmap.py"))
        heatmap = importlib.util.module_from_spec(spec)
        spec.loader.exec_module(heatmap)
        with tempfile.TemporaryDirectory() as tmp:
            doc = Path(tmp) / "unit.md"
            text = ("## Function `unit`\n\n## Results\n\n### `unit`\n\n| ISA | Linux | Windows | macOS | `equal` | `extra` |\n"
                    "|---|---|---|---|---|---|\n| x86-64 | ✅ | ✅ | ✅ | ✅ | ✅ |\n"
                    "| ARM64 | ✅ | ✅ | ✅ | ✅ |  |\n| RISC-V | ✅ |  |  | ✅ | ✅ |\n")
            with patch.object(heatmap.glob, "glob", return_value=[str(doc)]):
                doc.write_text(text)
                self.assertEqual(heatmap.functions(), [("unit", "unit", 2)])
                for broken in (text.split("## Results")[0], text + text, text.replace("ARM64", "x86-64"), text.replace(" | ✅ | ✅ |\n", " |\n"),
                               text.replace("RISC-V | ✅ |  |", "RISC-V | ✅ | ✅ |"),
                               text.replace("`equal`", "`unknown`")):
                    doc.write_text(broken)
                    with self.assertRaises(ValueError):
                        heatmap.functions()


class ReceiptTests(unittest.TestCase):
    def setUp(self):
        temporary = tempfile.TemporaryDirectory()
        self.addCleanup(temporary.cleanup)
        self.root = Path(temporary.name)
        self.build = self.root / "build"
        self.results = self.root / "results"
        self.results.mkdir()
        self.source = self.root / "lean/Proofs/ARM64/NativeEqual.lean"
        self.source.parent.mkdir(parents=True)
        self.source.write_text("-- synthetic source fixture\n")
        image = self.root / IMAGE
        image.parent.mkdir(parents=True)
        shutil.copyfile(REPOSITORY / IMAGE, image)
        for target in tick.ARM64_TARGETS:
            directory = self.build / target
            directory.mkdir(parents=True)
            for name in ("sha256.o", "libasm-crypto.a", LINKED_NAME):
                shutil.copyfile(REPOSITORY / "build" / target / name, directory / name)
            (self.results / f"results-{target}.txt").write_text("FUNCTION crypto_sha256 PASS\n")
        artifacts = check_artifacts(self.build, model_image(self.root))
        self.commit = "1" * 40
        self.receipt = {"schema": 1, "function": "crypto_sha256", "proof_id": "equal", "isa": "arm64",
                        "theorem": "Crypto.ARM64.sha256.equal", "checked": True,
                        "targets": list(tick.ARM64_TARGETS), "expected_manifest_sha256": "2" * 64,
                        "expected_statement_sha256": digest(tick.EXPECTED.encode()),
                        "source_sha256": {str(self.source.relative_to(self.root)): digest(self.source.read_bytes())},
                        "artifacts": artifacts, "supporting_checks": "passed",
                        "kernel_replay": "fresh kernel; successful exit", "statement_comparison": "passed",
                        "git_commit": self.commit}
        self.path = self.root / "checked-equal.json"
        self.git_patch = patch.object(tick.subprocess, "check_output", return_value=self.commit + "\n")
        self.git_patch.start()
        self.addCleanup(self.git_patch.stop)
        self.graphs = {isa: {} for isa, _ in tick.ISAS}

    def write(self):
        self.path.write_text(json.dumps(self.receipt))
        return self.path

    def valid(self):
        return tick.validate_equal_receipt(self.write(), self.build, self.root)

    def test_current_legacy_receipt_keeps_equal_blank(self):
        self.assertTrue(self.valid())
        table = tick.table("crypto_sha256", "L2", self.results, self.graphs, {}, equal_checked=True)
        self.assertIn("| ARM64 | ✅ | ✅ | ✅ |  |", table)
        self.assertIn("| x86-64 |  |  |  |  |", table)
        self.assertIn("| RISC-V |  |  |  |  |", table)

    def test_missing_receipt_keeps_runtime_results(self):
        self.assertFalse(tick.checked_equal(None, self.build, self.root))
        table = tick.table("crypto_sha256", "L2", self.results, self.graphs, {})
        self.assertIn("| ARM64 | ✅ | ✅ | ✅ |  |", table)

    def test_reject_incomplete_or_wrong_claims(self):
        changes = [("checked", False), ("schema", True), ("function", "other"), ("isa", "x86_64"),
                   ("targets", tick.ARM64_TARGETS[:2]), ("statement_comparison", "failed"),
                   ("kernel_replay", "not performed"), ("expected_statement_sha256", "0" * 64),
                   ("expected_manifest_sha256", ""), ("git_commit", "0" * 40), ("source_sha256", {})]
        original = copy.deepcopy(self.receipt)
        for key, value in changes:
            with self.subTest(key=key):
                self.receipt = copy.deepcopy(original)
                self.receipt[key] = value
                with self.assertRaises(ValueError):
                    self.valid()

    def test_reject_stale_semantics(self):
        self.write()
        self.source.write_text("-- changed semantic source\n")
        with self.assertRaisesRegex(ValueError, "semantic dependency"):
            tick.validate_equal_receipt(self.path, self.build, self.root)

    def test_reject_stale_build(self):
        self.write()
        (self.build / "macos-arm64/sha256.o").write_bytes(b"changed")
        with self.assertRaisesRegex(ValueError, "archive differs"):
            tick.validate_equal_receipt(self.path, self.build, self.root)

    def test_reject_incomplete_artifact_checks(self):
        self.receipt["artifacts"][1]["object_unwind_checked"] = False
        with self.assertRaisesRegex(ValueError, "artifact evidence differs"):
            self.valid()

    def test_reject_source_escape(self):
        self.receipt["source_sha256"]["../outside"] = "0" * 64
        with self.assertRaisesRegex(ValueError, "semantic dependency"):
            self.valid()

    def test_malformed_receipt_leaves_proof_empty(self):
        self.path.write_text("{broken")
        with patch.object(tick, "print"):
            self.assertFalse(tick.checked_equal(self.path, self.build, self.root))


class X86ReceiptTests(unittest.TestCase):
    def test_current_legacy_receipt_keeps_equal_blank(self):
        from check_x86_64_equal_pin import EXPECTED, TARGETS, THEOREM
        with tempfile.TemporaryDirectory() as temporary:
            root = Path(temporary).resolve()
            commit = "3" * 40
            source = root / "NativeEqual.lean"
            source.write_text("-- synthetic test input\n")
            artifacts = [{"target": target} for target in TARGETS]
            receipt = {"schema": 1, "function": "crypto_sha256", "proof_id": "equal", "isa": "x86_64",
                       "theorem": THEOREM, "checked": True, "targets": TARGETS, "git_commit": commit,
                       "supporting_checks": "passed", "kernel_replay": "fresh kernel; successful exit",
                       "statement_comparison": "passed", "expected_manifest_sha256": "4" * 64,
                       "expected_statement_sha256": digest(EXPECTED.encode()), "artifacts": artifacts,
                       "source_sha256": {source.name: digest(source.read_bytes())}}
            receipt_path = root / "checked-equal-x86_64.json"
            receipt_path.write_text(json.dumps(receipt))
            with (patch.object(tick.subprocess, "check_output", return_value=commit),
                  patch("check_x86_64_equal_pin.source_paths", return_value=[source]),
                  patch("check_x86_64_equal_pin.check_artifacts", return_value=artifacts)):
                self.assertTrue(tick.checked_x86_equal(receipt_path, root, root))
                source.write_text("-- different source\n")
                with patch.object(tick, "print"):
                    self.assertFalse(tick.checked_x86_equal(receipt_path, root, root))
            for target in TARGETS:
                (root / f"results-{target}.txt").write_text("FUNCTION crypto_sha256 PASS\n")
            graphs = {isa: {} for isa, _ in tick.ISAS}
            table = tick.table("crypto_sha256", "L2", root, graphs, {}, x86_equal_checked=True)
            self.assertIn("| x86-64 | ✅ | ✅ | ✅ |  |", table)
            self.assertIn("| ARM64 |  |  |  |  |", table)
            (root / "results-windows-x86_64.txt").unlink()
            table = tick.table("crypto_sha256", "L2", root, graphs, {}, x86_equal_checked=True)
            self.assertIn("| x86-64 | ✅ |  | ✅ |  |", table)


class RISCV64ReceiptTests(unittest.TestCase):
    def test_current_legacy_receipt_keeps_equal_blank(self):
        from check_riscv64_equal_pin import receipt_fields
        with tempfile.TemporaryDirectory() as temporary:
            root = Path(temporary).resolve()
            commit = "3" * 40
            sources = {"proof.lean": "4" * 64}
            artifacts = {"target": "linux-riscv64"}
            receipt = receipt_fields(commit, artifacts, sources, "5" * 64)
            path = root / "checked-equal-riscv64.json"
            path.write_text(json.dumps(receipt))
            with (patch.object(tick.subprocess, "check_output", return_value=commit),
                  patch("check_riscv64_equal_pin.source_hashes", return_value=sources),
                  patch("check_riscv64_equal_pin.check_artifacts", return_value=artifacts)):
                self.assertTrue(tick.checked_riscv64_equal(path, root, root))
                receipt["git_commit"] = "6" * 40
                path.write_text(json.dumps(receipt))
                with patch.object(tick, "print"):
                    self.assertFalse(tick.checked_riscv64_equal(path, root, root))

            vectors = root / "results-linux-riscv64.txt"
            vectors.write_text("FUNCTION crypto_sha256 PASS\n")
            graphs = {isa: {} for isa, _ in tick.ISAS}
            table = tick.table("crypto_sha256", "L2", root, graphs, {}, riscv64_equal_checked=True)
            self.assertIn("| RISC-V | ✅ |  |  |  |", table)
            vectors.write_text("FUNCTION crypto_sha256 FAIL\n")
            table = tick.table("crypto_sha256", "L2", root, graphs, {}, riscv64_equal_checked=True)
            self.assertIn("| RISC-V |  |  |  |  |", table)


class SHA256AllProfileReceiptTests(unittest.TestCase):
    function = "crypto_sha256"
    native_targets = {
        "x86-64": ("linux-x86_64", "windows-x86_64", "macos-x86_64"),
        "ARM64": ("linux-arm64", "windows-arm64", "macos-arm64"),
        "RISC-V": ("linux-riscv64",),
    }

    def setUp(self):
        from sha256_equal import PROFILES, receipt

        temporary = tempfile.TemporaryDirectory()
        self.addCleanup(temporary.cleanup)
        self.root = Path(temporary.name)
        self.doc = self.root / "sha256.md"
        self.path = self.root / "checked-equal-sha256.json"
        targets = {target for group in self.native_targets.values() for target in group}
        self.assertEqual(set(PROFILES), targets | {
            f"{target}-sha" for target in targets if target != "linux-riscv64"
        })
        for target in targets:
            self.result(target).write_text(f"FUNCTION {self.function} PASS\n")

        fixtures = (
            patch.object(tick, "callers", return_value={}),
            patch.object(tick, "print"),
            patch("sha256_equal.subprocess.check_output", return_value="1" * 40),
            patch("sha256_equal.manifest", return_value={
                "expected_statement_sha256": "2" * 64, "source_closure_sha256": "3" * 64
            }),
            patch("sha256_equal.check", return_value={
                target: {"image_sha256": digest(target.encode())} for target in PROFILES
            }),
        )
        for fixture in fixtures:
            fixture.start()
            self.addCleanup(fixture.stop)
        native_logs = {"sha256-native.log": "4" * 64, "sha256-production.log": "5" * 64}
        self.receipt = receipt(REPOSITORY, self.root, "6" * 64, native_logs)

    def result(self, target):
        return self.root / f"results-{target}.txt"

    def render(self, receipt, function="crypto_sha256"):
        self.doc.write_text("## Results\n")
        self.path.write_text(json.dumps(receipt))
        with patch.object(tick, "documented", return_value=[(self.doc, [(function, "L2")])]):
            tick.cli([str(self.root), str(self.root), "--sha256-equal-receipt", str(self.path)])
        return self.doc.read_text()

    def assert_rows(self, table, *, missing_target=None, receipt_valid=True):
        rows = []
        for label, targets in self.native_targets.items():
            cells = ["✅" if target != missing_target else "" for target in targets]
            cells.extend([""] * (3 - len(cells)))
            equal = "✅" if receipt_valid and missing_target not in targets else ""
            rows.append("| " + " | ".join([label, *cells, equal]) + " |")
        self.assertEqual(table.splitlines()[-3:], rows)

    def test_current_receipt_awards_equal_for_all_isas(self):
        self.assert_rows(self.render(self.receipt))

    def test_current_receipt_applies_only_to_sha256(self):
        other = "another_function"
        for targets in self.native_targets.values():
            for target in targets:
                self.result(target).write_text(f"FUNCTION {other} PASS\n")
        self.assert_rows(self.render(self.receipt, other), receipt_valid=False)

    def test_incomplete_or_wrong_receipt_keeps_all_equal_cells_blank(self):
        for field in ("profiles", "artifacts", "native_log_sha256"):
            for key in self.receipt[field]:
                with self.subTest(field=field, missing=key):
                    incomplete = copy.deepcopy(self.receipt)
                    del incomplete[field][key]
                    self.assert_rows(self.render(incomplete), receipt_valid=False)
        wrong_profiles = copy.deepcopy(self.receipt)
        wrong_profiles["profiles"]["linux-arm64-sha"]["theorem"] = (
            self.receipt["profiles"]["linux-arm64"]["theorem"]
        )
        self.assert_rows(self.render(wrong_profiles), receipt_valid=False)
        for field, value in (("git_commit", "0" * 40), ("function", "another_function")):
            with self.subTest(field=field):
                self.assert_rows(self.render(dict(self.receipt, **{field: value})), receipt_valid=False)

    def test_each_isa_requires_its_own_native_results(self):
        for targets in self.native_targets.values():
            for target in targets:
                with self.subTest(target=target):
                    result = self.result(target)
                    result.unlink()
                    self.assert_rows(self.render(self.receipt), missing_target=target)
                    result.write_text(f"FUNCTION {self.function} FAIL\n")
                    self.assert_rows(self.render(self.receipt), missing_target=target)
                    result.write_text(f"FUNCTION {self.function} PASS\n")


class HmacReceiptTests(unittest.TestCase):
    def test_artifact_sequences_survive_receipt_json(self):
        from hmac_equal import checked_receipt, evidence, HMAC, raw_json, validate_receipt

        with tempfile.TemporaryDirectory() as temporary:
            root = Path(temporary)
            artifacts = {"linux-riscv64": {"calls": [(24, "leaf")], "runner_sha256": "2" * 64}}
            (root / f"{HMAC.name}-axioms.log").write_text(
                "".join(f"AXIOMS PASS {theorem}: passed\n" for theorem in sorted(HMAC.theorems))
            )
            with (patch("hmac_equal.commit", return_value="4" * 40),
                  patch("hmac_equal.source_hashes", return_value={"proof.lean": "3" * 64}),
                  patch("hmac_equal.check_artifacts", return_value=artifacts)):
                support = json.loads(raw_json(evidence(root, root, root)))
                selected = {"source_closure_sha256": support["source_closure_sha256"]}
                receipt = checked_receipt(root, root, selected, "5" * 64, support)
                stored = json.loads(raw_json(receipt))
                self.assertEqual(receipt, stored)
                self.assertEqual(set(validate_receipt(root, root, stored)), set(HMAC.targets))
                support["artifacts"]["linux-riscv64"]["runner_sha256"] = "6" * 64
                with self.assertRaisesRegex(ValueError, "proof evidence differs: artifacts"):
                    checked_receipt(root, root, selected, "5" * 64, support)

    def test_requires_current_linux_claim_and_transitive_vector_pass(self):
        from hmac_equal import receipt_fields

        with tempfile.TemporaryDirectory() as temporary:
            root = Path(temporary).resolve()
            path = root / "checked-equal-hmac-sha256.json"
            artifacts = {"linux-riscv64": {"runner_sha256": "2" * 64}}
            sources = {"proof.lean": "3" * 64}
            with (patch("hmac_equal.commit", return_value="4" * 40),
                  patch("hmac_equal.source_hashes", return_value=sources),
                  patch("hmac_equal.check_artifacts", return_value=artifacts)):
                receipt = receipt_fields(root, root, "5" * 64)
                path.write_text(json.dumps(receipt))
                claims = tick.checked_hmac_equal(path, root, root)
                self.assertEqual(claims["linux-riscv64"],
                                 {"crypto_hmac_sha256", "crypto_hmac_key", "crypto_hmac_finish"})
                with patch("hmac_equal.check_artifacts", return_value={}):
                    with patch.object(tick, "print"):
                        self.assertFalse(tick.checked_hmac_equal(path, root, root))

            entry = "crypto_hmac_sha256"
            helper = "crypto_hmac_key"
            graphs = {isa: {helper: {entry}} for isa, _ in tick.ISAS}
            roles = {entry: "L2", helper: "L0"}

            vectors = root / "results-linux-riscv64.txt"
            vectors.write_text(f"FUNCTION {entry} PASS\n")
            table = tick.table(helper, "L0", root, graphs, roles, hmac_claims=claims)
            self.assertIn("| RISC-V | ✅ |  |  |  |", table)
            table = tick.table(helper, "L0", root, graphs, roles, hmac_key_all_profiles=True)
            self.assertIn("| RISC-V | ✅ |  |  | ✅ |", table)

            vectors.write_text(f"FUNCTION {entry} FAIL\n")
            table = tick.table(helper, "L0", root, graphs, roles, hmac_key_all_profiles=True)
            self.assertIn("| RISC-V |  |  |  |  |", table)


class HmacKeyReceiptTests(unittest.TestCase):
    def test_rejects_wrong_pin_incomplete_profiles_and_mismatched_sha(self):
        import hmac_key_equal as key

        root = Path("/candidate")
        build = root / "build"
        identity = {
            "expected_statement_sha256": "1" * 64,
            "source_closure_sha256": "2" * 64,
            "callee_expected_statement_sha256": "3" * 64,
        }
        logs = {name: "4" * 64 for name in key.LOGS}
        linked = {
            profile: {"routines": {"crypto_hmac_key": {"call_target": 16}, "crypto_sha256": {"entry_address": 16}}}
            for profile in key.PROFILES
        }
        with (patch.object(key, "manifest", return_value=identity),
              patch.object(key, "check", return_value=linked),
              patch.object(key.subprocess, "check_output", return_value="5" * 40)):
            valid = key.receipt(root, build, key.digest(key.encode(identity)), logs)
            key.validate_receipt(root, build, valid)

            wrong_pin = {**valid, "expected_manifest_sha256": "0" * 64}
            incomplete = copy.deepcopy(valid)
            del incomplete["artifacts"]["windows-arm64-sha"]
            wrong_sha = copy.deepcopy(valid)
            wrong_sha["artifacts"]["macos-x86_64-sha"]["routines"]["crypto_sha256"]["entry_address"] = 32
            missing_callee_replay = {**valid, "callee_fresh_kernel": []}
            for receipt in (wrong_pin, incomplete, wrong_sha, missing_callee_replay):
                with self.assertRaises(ValueError):
                    key.validate_receipt(root, build, receipt)


class HkdfReceiptTests(unittest.TestCase):
    def test_legacy_receipt_cannot_drive_all_profile_hkdf_ticks(self):
        from hmac_equal import HKDF, receipt_fields

        with tempfile.TemporaryDirectory() as temporary:
            root = Path(temporary).resolve()
            path = root / HKDF.receipt
            artifacts = {"linux-riscv64": {"runner_sha256": "2" * 64}}
            with (patch("hmac_equal.commit", return_value="4" * 40),
                  patch("hmac_equal.source_hashes", return_value={"proof.lean": "3" * 64}),
                  patch("check_hkdf_linked_images.check", return_value=artifacts)):
                receipt = receipt_fields(root, root, "5" * 64, HKDF)
                path.write_text(json.dumps(receipt))
                claims = tick.checked_hmac_equal(path, root, root, hkdf=True)
                self.assertEqual(claims["linux-riscv64"], {"crypto_hkdf_extract", "crypto_hkdf_expand"})

                receipt["claims"]["linux-riscv64"]["theorems"].pop("crypto_hkdf_expand")
                path.write_text(json.dumps(receipt))
                with patch.object(tick, "print"):
                    self.assertFalse(tick.checked_hmac_equal(path, root, root, hkdf=True))

            vectors = root / "results-linux-riscv64.txt"
            vectors.write_text("FUNCTION crypto_hkdf_extract PASS\nFUNCTION crypto_hkdf_expand FAIL\n")
            graphs = {isa: {} for isa, _ in tick.ISAS}
            extract = tick.table("crypto_hkdf_extract", "L2", root, graphs, {}, hkdf_claims=claims)
            expand = tick.table("crypto_hkdf_expand", "L2", root, graphs, {}, hkdf_claims=claims)
            self.assertIn("| RISC-V | ✅ |  |  |  |", extract)
            self.assertIn("| RISC-V |  |  |  |  |", expand)
            vectors.write_text("FUNCTION crypto_hkdf_expand PASS\n")
            expand = tick.table("crypto_hkdf_expand", "L2", root, graphs, {}, hkdf_claims=claims)
            self.assertIn("| RISC-V | ✅ |  |  |  |", expand)


class KeccakReceiptTests(unittest.TestCase):
    def test_requires_keccak_receipt_and_all_supported_platform_tests(self):
        from hmac_equal import KECCAK, receipt_fields

        with tempfile.TemporaryDirectory() as temporary:
            root = Path(temporary).resolve()
            receipt_path = root / KECCAK.receipt
            targets = set(KECCAK.targets) | {
                f"{os}-{isa}-sha" for os in ("linux", "windows", "macos")
                for isa in ("arm64", "x86_64")
            }
            self.assertEqual(len(targets), 13)
            artifacts = {target: {"image_sha256": "2" * 64} for target in targets}
            with (patch("hmac_equal.commit", return_value="4" * 40),
                  patch("hmac_equal.source_hashes", return_value={"proof.lean": "3" * 64}),
                  patch("check_keccak_linked_images.check", return_value=artifacts)):
                receipt = receipt_fields(root, root, "5" * 64, KECCAK)
                receipt_path.write_text(json.dumps(receipt))
                claims = tick.checked_hmac_equal(receipt_path, root, root, keccak=True)
                self.assertEqual(set(claims), targets)

                for field in ("claims", "artifacts"):
                    for target in sorted(targets):
                        with self.subTest(missing=target, field=field), patch.object(tick, "print"):
                            incomplete = dict(receipt, **{field: {
                                profile: value for profile, value in receipt[field].items()
                                if profile != target
                            }})
                            receipt_path.write_text(json.dumps(incomplete))
                            self.assertFalse(tick.checked_hmac_equal(receipt_path, root, root, keccak=True))

            graphs = {isa: {} for isa, _ in tick.ISAS}
            function = "crypto_keccak256"
            for target in KECCAK.targets:
                (root / f"results-{target}.txt").write_text(f"FUNCTION {function} PASS\n")
            ready = tick.table(function, "L2", root, graphs, {}, keccak_claims=claims)
            self.assertIn("| x86-64 | ✅ | ✅ | ✅ | ✅ |", ready)
            self.assertIn("| RISC-V | ✅ |  |  | ✅ |", ready)

            (root / "results-windows-x86_64.txt").write_text(f"FUNCTION {function} FAIL\n")
            incomplete = tick.table(function, "L2", root, graphs, {}, keccak_claims=claims)
            self.assertIn("| x86-64 | ✅ |  | ✅ |  |", incomplete)


class BlsG2DoubleReceiptTests(unittest.TestCase):
    def test_receipt_rejects_missing_accelerated_profile_and_stale_binding(self):
        from hmac_equal import BLS_G2_DOUBLE, receipt_fields

        with tempfile.TemporaryDirectory() as temporary:
            root = Path(temporary)
            path = root / BLS_G2_DOUBLE.receipt
            artifacts = {profile: {"image_sha256": "2" * 64} for profile in BLS_G2_DOUBLE.claims}
            with (patch("hmac_equal.commit", return_value="4" * 40),
                  patch("hmac_equal.source_hashes", return_value={"proof.lean": "3" * 64}),
                  patch("check_bls_g2_double_linked_images.check", return_value=artifacts),
                  patch.object(tick, "print")):
                receipt = receipt_fields(root, root, "5" * 64, BLS_G2_DOUBLE)
                path.write_text(json.dumps(receipt))
                self.assertEqual(set(tick.checked_hmac_equal(path, root, root, bls_g2_double=True)),
                                 set(BLS_G2_DOUBLE.claims))
                incomplete = copy.deepcopy(receipt)
                incomplete["claims"].pop("linux-x86_64-sha")
                path.write_text(json.dumps(incomplete))
                self.assertFalse(tick.checked_hmac_equal(path, root, root, bls_g2_double=True))
                path.write_text(json.dumps(receipt))
                artifacts["linux-x86_64-sha"]["image_sha256"] = "6" * 64
                self.assertFalse(tick.checked_hmac_equal(path, root, root, bls_g2_double=True))


class AesCoreReceiptTests(unittest.TestCase):
    def test_aes_leaf_requires_complete_target_receipt_and_caller_vectors(self):
        from hmac_equal import AES_CORE, receipt_fields

        with tempfile.TemporaryDirectory() as temporary:
            root = Path(temporary).resolve()
            path = root / AES_CORE.receipt
            artifacts = {target: {"image_sha256": "2" * 64} for target in AES_CORE.targets}
            with (patch("hmac_equal.commit", return_value="4" * 40),
                  patch("hmac_equal.source_hashes", return_value={"proof.lean": "3" * 64}),
                  patch("check_aes128_ctr_linked_images.check", return_value=artifacts)):
                receipt = receipt_fields(root, root, "5" * 64, AES_CORE)
                path.write_text(json.dumps(receipt))
                claims = tick.checked_hmac_equal(path, root, root, aes_core=True)
                self.assertEqual(set(claims), set(AES_CORE.targets))
                receipt["claims"]["macos-arm64"]["theorems"].pop("crypto_aes128_mix")
                path.write_text(json.dumps(receipt))
                with patch.object(tick, "print"):
                    self.assertFalse(tick.checked_hmac_equal(path, root, root, aes_core=True))

            helper = "crypto_aes128_mix"
            entry = "crypto_aes128_ctr"
            graphs = {isa: {helper: {entry}} for isa, _ in tick.ISAS}
            roles = {helper: "L0", entry: "L2"}
            for target in AES_CORE.targets:
                (root / f"results-{target}.txt").write_text(f"FUNCTION {entry} PASS\n")
            legacy = tick.table(helper, "L0", root, graphs, roles, aes_core_claims=claims)
            self.assertIn("| ARM64 | ✅ | ✅ | ✅ |  |", legacy)
            self.assertIn("| RISC-V | ✅ |  |  |  |", legacy)
            from aes128_mix_equal import LOGS, PROFILES, digest as hash_mix, encode, receipt, validate_receipt
            manifest = {"expected_statement_sha256": "7" * 64, "source_closure_sha256": "8" * 64}
            mix_artifacts = {profile: {"image_sha256": "9" * 64} for profile in PROFILES}
            with (patch("aes128_mix_equal.manifest", return_value=manifest),
                  patch("aes128_mix_equal.subprocess.check_output", return_value="4" * 40),
                  patch("aes128_mix_equal.check", return_value=mix_artifacts)):
                mix_receipt = receipt(root, root, hash_mix(encode(manifest)), {log: "a" * 64 for log in LOGS})
                validate_receipt(root, root, mix_receipt)
            ready = tick.table(helper, "L0", root, graphs, roles, aes128_mix_all_profiles=True)
            self.assertIn("| ARM64 | ✅ | ✅ | ✅ | ✅ |", ready)
            self.assertIn("| RISC-V | ✅ |  |  | ✅ |", ready)
            (root / "results-macos-arm64.txt").write_text(f"FUNCTION {entry} FAIL\n")
            incomplete = tick.table(helper, "L0", root, graphs, roles, aes128_mix_all_profiles=True)
            self.assertIn("| ARM64 | ✅ | ✅ |  |  |", incomplete)


if __name__ == "__main__":
    unittest.main()
