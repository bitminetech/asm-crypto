#!/usr/bin/env python3
"""Check the target, receipt, and Results scope for X25519 inversion."""

import json
from pathlib import Path
import sys
from tempfile import TemporaryDirectory
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parent))
from hmac_equal import X25519_INVERT, source_digest
from tick_tables import ISAS, table

ROOT = Path(__file__).resolve().parents[2]
ENTRY = "crypto_x25519_invert"


class X25519InvertRegistrationTests(unittest.TestCase):
    def test_claims_bind_every_target_to_the_own_leaf(self):
        scope = json.loads((ROOT / "lean/verification-scope.json").read_text())["x25519_invert_equal"]
        self.assertEqual(X25519_INVERT.claims, {
            target: {"profile": metadata["abi"], "theorems": metadata["theorems"]}
            for target, metadata in scope["targets"].items()
        })
        self.assertEqual(len(scope["targets"]), 7)
        self.assertEqual(scope["targets"]["linux-riscv64"]["compressed_return_fetch_suffix_hex"], "1300")
        for metadata in scope["targets"].values():
            self.assertEqual(metadata["entries"], [ENTRY])
            self.assertTrue((ROOT / metadata["statement_modules"][ENTRY]).is_file())

    def test_receipt_needs_runtime_results_and_does_not_tick_siblings(self):
        with TemporaryDirectory() as directory:
            results = Path(directory)
            claims = {target: {ENTRY} for target in X25519_INVERT.claims}
            for target in claims:
                (results / f"results-{target}.txt").write_text("FUNCTION crypto_x25519 PASS\n")
            sibling = "crypto_x25519_add"
            graphs = {isa: {ENTRY: {"crypto_x25519"}, sibling: {"crypto_x25519"}} for isa, _ in ISAS}
            roles = {"crypto_x25519": "L2"}
            def row(symbol):
                return table(symbol, "L0", results, graphs, roles, x25519_invert_claims=claims)

            self.assertIn("| ARM64 | ✅ | ✅ | ✅ | ✅ |", row(ENTRY))
            self.assertIn("| ARM64 | ✅ | ✅ | ✅ |  |", row(sibling))
            (results / "results-windows-arm64.txt").unlink()
            self.assertIn("| ARM64 | ✅ |  | ✅ |  |", row(ENTRY))

    def test_results_digest_rejects_missing_claim_table(self):
        with TemporaryDirectory() as directory:
            root = Path(directory)
            doc = root / X25519_INVERT.documentation
            doc.parent.mkdir(parents=True)
            text = (ROOT / X25519_INVERT.documentation).read_text()
            doc.write_text(text)
            original = source_digest(root, doc, X25519_INVERT)
            head, tail = text.split(f"### `{ENTRY}`", 1)
            doc.write_text(head + f"### `{ENTRY}`" + tail.replace("| ARM64 | ✅ | ✅ | ✅ |  |",
                                                                   "| ARM64 | ✅ | ✅ | ✅ | ✅ |", 1))
            self.assertEqual(source_digest(root, doc, X25519_INVERT), original)
            doc.write_text(head + "### `missing`" + tail)
            with self.assertRaisesRegex(ValueError, "unrecognized x25519-invert Results content"):
                source_digest(root, doc, X25519_INVERT)


if __name__ == "__main__":
    unittest.main()
