#!/usr/bin/env python3
"""Verify that the SHA-512 init receipt authorizes only its registered claim."""

import json
from pathlib import Path
from tempfile import TemporaryDirectory
import unittest
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from tick_tables import ISAS, table
from hmac_equal import SHA512_INIT, source_digest


class SHA512InitRegistrationTests(unittest.TestCase):
    def test_receipt_scope_and_native_vector_gate(self):
        self.assertEqual(set(SHA512_INIT.claims), {
            "linux-arm64", "linux-riscv64", "linux-x86_64",
            "macos-arm64", "macos-x86_64", "windows-arm64", "windows-x86_64",
        })
        root = Path(__file__).resolve().parents[2]
        scope = json.loads((root / "lean/verification-scope.json").read_text())["sha512_init_equal"]
        self.assertEqual(SHA512_INIT.claims, {
            target: {"profile": entry["abi"], "theorems": entry["theorems"]}
            for target, entry in scope["targets"].items()
        })
        claims = {target: set(claim["theorems"]) for target, claim in SHA512_INIT.claims.items()}
        self.assertTrue(all(functions == {"crypto_sha512_init"} for functions in claims.values()))
        graphs = {isa: {} for isa, _ in ISAS}
        with TemporaryDirectory() as tmp:
            results = Path(tmp)
            for target in claims:
                (results / f"results-{target}.txt").write_text(
                    "FUNCTION crypto_sha512_init PASS\nFUNCTION crypto_sha512_update PASS\n")
            init = table("crypto_sha512_init", "L2", results, graphs, {}, sha512_init_claims=claims)
            self.assertIn("| ARM64 | ✅ | ✅ | ✅ | ✅ |", init)
            update = table("crypto_sha512_update", "L2", results, graphs, {}, sha512_init_claims=claims)
            self.assertIn("| ARM64 | ✅ | ✅ | ✅ |  |", update)
            (results / "results-windows-arm64.txt").unlink()
            init = table("crypto_sha512_init", "L2", results, graphs, {}, sha512_init_claims=claims)
            self.assertIn("| ARM64 | ✅ |  | ✅ |  |", init)

    def test_results_normalization_requires_all_documented_tables(self):
        root = Path(__file__).resolve().parents[2]
        source = (root / SHA512_INIT.documentation).read_text()
        with TemporaryDirectory() as tmp:
            root = Path(tmp)
            doc = root / SHA512_INIT.documentation
            doc.parent.mkdir(parents=True)
            doc.write_text(source)
            original = source_digest(root, doc, SHA512_INIT)
            doc.write_text(source.replace("| ARM64 |  |  |  |  |", "| ARM64 | ✅ |  |  |  |", 1))
            self.assertEqual(source_digest(root, doc, SHA512_INIT), original)
            doc.write_text(source.replace("### `crypto_sha512_update`", "### `missing`"))
            with self.assertRaisesRegex(ValueError, "unrecognized sha512-init Results content"):
                source_digest(root, doc, SHA512_INIT)


if __name__ == "__main__":
    unittest.main()
