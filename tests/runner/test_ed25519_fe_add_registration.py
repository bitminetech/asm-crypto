#!/usr/bin/env python3
"""Verify that the Ed25519 field addition receipt only authorizes its registered claim."""

import json
from pathlib import Path
import sys
from tempfile import TemporaryDirectory
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parent))
from tick_tables import ISAS, table
from hmac_equal import ED25519_FE_ADD, source_digest


class Ed25519FeAddRegistrationTests(unittest.TestCase):
    def test_receipt_scope_and_native_vector_gate(self):
        root = Path(__file__).resolve().parents[2]
        scope = json.loads((root / "lean/verification-scope.json").read_text())["ed25519_fe_add_equal"]
        self.assertEqual(ED25519_FE_ADD.claims, {
            target: {"profile": entry["abi"], "theorems": entry["theorems"]}
            for target, entry in scope["targets"].items()
        })
        baseline = {
            "linux-arm64", "linux-riscv64", "linux-x86_64", "macos-arm64",
            "macos-x86_64", "windows-arm64", "windows-x86_64",
        }
        self.assertEqual(set(ED25519_FE_ADD.claims), baseline | {x + "-sha" for x in baseline if x != "linux-riscv64"})
        self.assertEqual(scope["targets"]["linux-riscv64"]["compressed_return_fetch_suffix_hex"], "1300")
        claims = {target: set(claim["theorems"]) for target, claim in ED25519_FE_ADD.claims.items()}
        self.assertTrue(all(functions == {"crypto_ed25519_fe_add"} for functions in claims.values()))
        graph = {"crypto_ed25519_fe_add": {"crypto_ed25519_public_key"}, "crypto_ed25519_fe_sub": {"crypto_ed25519_public_key"}}
        graphs = {isa: graph for isa, _ in ISAS}
        roles = {"crypto_ed25519_public_key": "L2"}
        with TemporaryDirectory() as tmp:
            results = Path(tmp)
            for target in claims:
                (results / f"results-{target}.txt").write_text("FUNCTION crypto_ed25519_public_key PASS\n")
            add = table("crypto_ed25519_fe_add", "L0", results, graphs, roles, ed25519_fe_add_claims=claims)
            self.assertIn("| ARM64 | ✅ | ✅ | ✅ | ✅ |", add)
            sub = table("crypto_ed25519_fe_sub", "L0", results, graphs, roles, ed25519_fe_add_claims=claims)
            self.assertIn("| ARM64 | ✅ | ✅ | ✅ |  |", sub)
            (results / "results-windows-arm64.txt").unlink()
            add = table("crypto_ed25519_fe_add", "L0", results, graphs, roles, ed25519_fe_add_claims=claims)
            self.assertIn("| ARM64 | ✅ |  | ✅ |  |", add)

    def test_results_normalization_requires_every_documented_table(self):
        root = Path(__file__).resolve().parents[2]
        body = (root / ED25519_FE_ADD.documentation).read_text()
        with TemporaryDirectory() as tmp:
            root = Path(tmp)
            doc = root / ED25519_FE_ADD.documentation
            doc.parent.mkdir(parents=True)
            doc.write_text(body)
            original = source_digest(root, doc, ED25519_FE_ADD)
            doc.write_text(body.replace("| ARM64 |  |  |  |  |", "| ARM64 | ✅ |  |  |  |", 1))
            self.assertEqual(source_digest(root, doc, ED25519_FE_ADD), original)
            doc.write_text(body.replace("### `crypto_ed25519_fe_sub`", "### `missing`"))
            with self.assertRaisesRegex(ValueError, "unrecognized ed25519-fe-add Results content"):
                source_digest(root, doc, ED25519_FE_ADD)


if __name__ == "__main__":
    unittest.main()
