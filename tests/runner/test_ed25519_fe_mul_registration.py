#!/usr/bin/env python3
"""Check the target, receipt, and Results scope for Ed25519 field multiplication."""

import json
from pathlib import Path
import sys
from tempfile import TemporaryDirectory
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parent))
from hmac_equal import ED25519_FE_MUL, source_digest
from tick_tables import ISAS, table

ROOT = Path(__file__).resolve().parents[2]
ENTRY = "crypto_ed25519_fe_mul"


class Ed25519FeMulRegistrationTests(unittest.TestCase):
    def test_claims_bind_every_target_to_the_own_leaf(self):
        scope = json.loads((ROOT / "lean/verification-scope.json").read_text())["ed25519_fe_mul_equal"]
        self.assertEqual(ED25519_FE_MUL.claims, {
            target: {"profile": metadata["abi"], "theorems": metadata["theorems"]}
            for target, metadata in scope["targets"].items()
        })
        self.assertEqual(len(scope["targets"]), 13)
        self.assertEqual(scope["targets"]["linux-riscv64"]["compressed_return_fetch_suffix_hex"], "1300")
        for metadata in scope["targets"].values():
            self.assertEqual(metadata["entries"], [ENTRY])
            self.assertTrue((ROOT / metadata["statement_modules"][ENTRY]).is_file())

    def test_receipt_needs_runtime_results_and_does_not_tick_siblings(self):
        with TemporaryDirectory() as directory:
            results = Path(directory)
            claims = {target: {ENTRY} for target in ED25519_FE_MUL.claims}
            for target in claims:
                (results / f"results-{target}.txt").write_text("FUNCTION crypto_ed25519_public_key PASS\n")
            sibling = "crypto_ed25519_fe_add"
            graphs = {isa: {ENTRY: {"crypto_ed25519_public_key"}, sibling: {"crypto_ed25519_public_key"}} for isa, _ in ISAS}
            roles = {"crypto_ed25519_public_key": "L2"}
            def row(symbol):
                return table(symbol, "L0", results, graphs, roles, ed25519_fe_mul_claims=claims)

            self.assertIn("| ARM64 | ✅ | ✅ | ✅ | ✅ |", row(ENTRY))
            self.assertIn("| ARM64 | ✅ | ✅ | ✅ |  |", row(sibling))
            (results / "results-windows-arm64.txt").unlink()
            self.assertIn("| ARM64 | ✅ |  | ✅ |  |", row(ENTRY))

    def test_results_digest_rejects_missing_claim_table(self):
        with TemporaryDirectory() as directory:
            root = Path(directory)
            doc = root / ED25519_FE_MUL.documentation
            doc.parent.mkdir(parents=True)
            text = (ROOT / ED25519_FE_MUL.documentation).read_text()
            doc.write_text(text)
            original = source_digest(root, doc, ED25519_FE_MUL)
            head, tail = text.split(f"### `{ENTRY}`", 1)
            doc.write_text(head + f"### `{ENTRY}`" + tail.replace("| ARM64 | ✅ | ✅ | ✅ |  |",
                                                                   "| ARM64 | ✅ | ✅ | ✅ | ✅ |", 1))
            self.assertEqual(source_digest(root, doc, ED25519_FE_MUL), original)
            doc.write_text(head + "### `missing`" + tail)
            with self.assertRaisesRegex(ValueError, "unrecognized ed25519-fe-mul Results content"):
                source_digest(root, doc, ED25519_FE_MUL)


if __name__ == "__main__":
    unittest.main()
