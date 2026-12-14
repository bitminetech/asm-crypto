#!/usr/bin/env python3
"""Check X25519's target, typed theorem, and Results registration."""

import json
from pathlib import Path
import sys
from tempfile import TemporaryDirectory
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parent))
from check_x25519_linked_images import TARGETS, expected_images
from hmac_equal import X25519, expected_statement, source_digest
from tick_tables import ISAS, table

ROOT = Path(__file__).resolve().parents[2]
ENTRY = "crypto_x25519"


class X25519RegistrationTests(unittest.TestCase):
    def test_external_verifier_checks_the_current_ladder(self):
        workflow = (ROOT / ".github/workflows/arm64-equal-pin.yml").read_text()
        verify = workflow.split("      - name: Validate X25519 on the seven targets\n", 1)[1]
        verify = verify.split("      - name: Validate Ed25519 scalar Montgomery", 1)[0]
        self.assertIn("hmac_equal.py verify --x25519 ", verify)
        self.assertIn("--evidence proof-downloads/x25519-proof-checks", verify)
        self.assertIn("name: x25519-equal-checked", verify)
        self.assertEqual(verify.count("outputs.successful_jobs), 'x25519-proofs')"), 2)
        self.assertNotIn("false }}", verify)

    def test_claims_bind_every_target_to_the_top_level_statement(self):
        scope = json.loads((ROOT / "lean/verification-scope.json").read_text())["x25519_equal"]
        self.assertEqual(X25519.claims, {
            target: {"profile": metadata["abi"], "theorems": metadata["theorems"]}
            for target, metadata in scope["targets"].items()
        })
        self.assertEqual(len(scope["targets"]), 13)
        for target, metadata in scope["targets"].items():
            if target.endswith("-sha"):
                self.assertEqual(metadata, scope["targets"][target.removesuffix("-sha")])
        self.assertEqual(scope["targets"]["linux-riscv64"]["compressed_return_fetch_suffix_hex"], "1300")
        for metadata in scope["targets"].values():
            self.assertEqual(metadata["entries"], [ENTRY])
            self.assertTrue((ROOT / metadata["statement_modules"][ENTRY]).is_file())
        pinned = expected_statement(X25519)
        self.assertTrue(pinned.startswith("import Proofs.X25519.AllEqual\n"))
        self.assertEqual(pinned.count("example : Crypto.Baseline.Stateless.Equal"), 3)
        for theorem in X25519.theorems:
            self.assertIn(theorem.removesuffix(".equal") + ".requirements", pinned)
            self.assertIn("  " + theorem + "\n", pinned)

    def test_linked_model_has_all_call_sites_and_helpers(self):
        for target in TARGETS:
            with self.subTest(target=target):
                images, offsets, calls = expected_images(ROOT, target)
                self.assertEqual(len(images), 7)
                self.assertEqual(len(calls), 24)
                self.assertEqual({routine for _, routine in calls}, set(offsets))
        self.assertEqual(expected_images(ROOT, "riscv64")[0]["entry"][1], bytes.fromhex("1300"))

    def test_receipt_needs_runtime_results_and_does_not_tick_siblings(self):
        with TemporaryDirectory() as directory:
            results = Path(directory)
            claims = {target: {ENTRY} for target in X25519.claims}
            for target in claims:
                (results / f"results-{target}.txt").write_text(f"FUNCTION {ENTRY} PASS\n")
            sibling = "crypto_x25519_add"
            graphs = {isa: {sibling: {ENTRY}} for isa, _ in ISAS}
            roles = {ENTRY: "L2"}

            def row(symbol, role, receipt):
                return table(symbol, role, results, graphs, roles, x25519_claims=receipt)

            self.assertIn("| ARM64 | ✅ | ✅ | ✅ | ✅ |", row(ENTRY, "L2", claims))
            self.assertIn("| RISC-V | ✅ |  |  | ✅ |", row(ENTRY, "L2", claims))
            self.assertIn("| ARM64 | ✅ | ✅ | ✅ |  |", row(ENTRY, "L2", None))
            self.assertIn("| ARM64 | ✅ | ✅ | ✅ |  |", row(sibling, "L0", claims))
            (results / "results-windows-arm64.txt").unlink()
            self.assertIn("| ARM64 | ✅ |  | ✅ |  |", row(ENTRY, "L2", claims))

    def test_results_digest_preserves_scope_and_pins_timing_contract(self):
        with TemporaryDirectory() as directory:
            root = Path(directory)
            doc = root / X25519.documentation
            doc.parent.mkdir(parents=True)
            text = (ROOT / X25519.documentation).read_text()
            doc.write_text(text)
            original = source_digest(root, doc, X25519)
            head, tail = text.split(f"### `{ENTRY}`", 1)
            doc.write_text(head + f"### `{ENTRY}`" + tail.replace("| ARM64 | ✅ | ✅ | ✅ |  |",
                                                                  "| ARM64 | ✅ | ✅ | ✅ | ✅ |", 1))
            self.assertEqual(source_digest(root, doc, X25519), original)
            doc.write_text(text.replace("environment profile, and disclosed status equal.", "environment profile equal."))
            self.assertNotEqual(source_digest(root, doc, X25519), original)
            doc.write_text(head + "### `missing`" + tail)
            with self.assertRaisesRegex(ValueError, "unrecognized x25519 Results content"):
                source_digest(root, doc, X25519)


if __name__ == "__main__":
    unittest.main()
