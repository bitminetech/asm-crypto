#!/usr/bin/env python3
"""Check ED25519_PUBLIC_KEY's target, typed theorem, and Results registration."""

import json
from pathlib import Path
import sys
from tempfile import TemporaryDirectory
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parent))
from check_ed25519_public_key_entry_image import CHILDREN, LAYOUT, MODEL
from hmac_equal import ED25519_PUBLIC_KEY, expected_statement, source_digest, validate_ed25519_public_key_requirements
from tick_tables import ISAS, table

ROOT = Path(__file__).resolve().parents[2]
ENTRY = "crypto_ed25519_public_key"


class Ed25519PublicKeyRegistrationTests(unittest.TestCase):
    def test_claims_bind_every_target_to_the_top_level_statement(self):
        scope = json.loads((ROOT / "lean/verification-scope.json").read_text())["ed25519_public_key_equal"]
        self.assertEqual(ED25519_PUBLIC_KEY.claims, {
            target: {"profile": metadata["abi"], "theorems": metadata["theorems"]}
            for target, metadata in scope["targets"].items()
        })
        self.assertEqual(len(scope["targets"]), 13)
        self.assertEqual(scope["targets"]["linux-riscv64"]["compressed_return_fetch_suffix_hex"], "0100")
        for metadata in scope["targets"].values():
            self.assertEqual(metadata["entries"], [ENTRY])
            self.assertTrue((ROOT / metadata["statement_modules"][ENTRY]).is_file())
        pinned = expected_statement(ED25519_PUBLIC_KEY)
        self.assertTrue(pinned.startswith("import Proofs.Ed25519PublicKey.AllEqual\n"))
        self.assertEqual(pinned.count("Stateless.Equal"), 3)
        for theorem in ED25519_PUBLIC_KEY.theorems:
            relative = theorem.removeprefix("Crypto.Ed25519.PublicKey.")
            self.assertIn(relative.removesuffix(".equal") + ".requirements", pinned)
            self.assertIn("  " + relative, pinned)
        validate_ed25519_public_key_requirements(ROOT, ED25519_PUBLIC_KEY)

    def test_linked_scope_covers_every_routine_and_literal(self):
        scope = json.loads((ROOT / "lean/verification-scope.json").read_text())["ed25519_public_key_equal"]
        self.assertEqual(scope["image"], MODEL)
        self.assertEqual(scope["artifact_check"], "tests/runner/check_ed25519_public_key_entry_image.py")
        self.assertEqual(set(CHILDREN), {
            "crypto_ed25519_expand", "crypto_ed25519_point_mul", "crypto_ed25519_point_encode",
        })
        self.assertEqual({isa: row[1] for isa, row in LAYOUT.items()}, {"x86_64": 89, "arm64": 112, "riscv64": 94})

    def test_receipt_needs_runtime_results_and_does_not_tick_siblings(self):
        with TemporaryDirectory() as directory:
            results = Path(directory)
            claims = {target: {ENTRY} for target in ED25519_PUBLIC_KEY.claims}
            for target in claims:
                (results / f"results-{target}.txt").write_text(f"FUNCTION {ENTRY} PASS\n")
            sibling = "crypto_ed25519_fe_add"
            graphs = {isa: {sibling: {ENTRY}} for isa, _ in ISAS}
            roles = {ENTRY: "L2"}

            def row(symbol, role, receipt):
                return table(symbol, role, results, graphs, roles, ed25519_public_key_claims=receipt)

            self.assertIn("| ARM64 | ✅ | ✅ | ✅ | ✅ |", row(ENTRY, "L2", claims))
            self.assertIn("| RISC-V | ✅ |  |  | ✅ |", row(ENTRY, "L2", claims))
            self.assertIn("| ARM64 | ✅ | ✅ | ✅ |  |", row(ENTRY, "L2", None))
            self.assertIn("| ARM64 | ✅ | ✅ | ✅ |  |", row(sibling, "L0", claims))
            (results / "results-windows-arm64.txt").unlink()
            self.assertIn("| ARM64 | ✅ |  | ✅ |  |", row(ENTRY, "L2", claims))

    def test_results_digest_preserves_scope_and_pins_timing_contract(self):
        with TemporaryDirectory() as directory:
            root = Path(directory)
            doc = root / ED25519_PUBLIC_KEY.documentation
            doc.parent.mkdir(parents=True)
            text = (ROOT / ED25519_PUBLIC_KEY.documentation).read_text()
            doc.write_text(text)
            original = source_digest(root, doc, ED25519_PUBLIC_KEY)
            head, tail = text.split(f"### `{ENTRY}`", 1)
            doc.write_text(head + f"### `{ENTRY}`" + tail.replace("| ARM64 | ✅ | ✅ | ✅ |  |",
                                                                  "| ARM64 | ✅ | ✅ | ✅ | ✅ |", 1))
            self.assertEqual(source_digest(root, doc, ED25519_PUBLIC_KEY), original)
            doc.write_text(text.replace("16-byte stack alignment", "8-byte stack alignment", 1))
            self.assertNotEqual(source_digest(root, doc, ED25519_PUBLIC_KEY), original)
            doc.write_text(head + "### `missing`" + tail)
            with self.assertRaisesRegex(ValueError, "unrecognized ed25519-public-key Results content"):
                source_digest(root, doc, ED25519_PUBLIC_KEY)


if __name__ == "__main__":
    unittest.main()
