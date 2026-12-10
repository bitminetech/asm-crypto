#!/usr/bin/env python3
"""Verify that the Ed25519 field reduction receipt only authorizes its registered claim."""

import json
from pathlib import Path
import sys
from tempfile import TemporaryDirectory
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parent))
from tick_tables import ISAS, table
from hmac_equal import ED25519_FE_FREEZE, source_digest, check_ed25519_fe_freeze_artifacts
from unittest.mock import patch


class Ed25519FeFreezeRegistrationTests(unittest.TestCase):
    def test_receipt_scope_and_native_vector_gate(self):
        root = Path(__file__).resolve().parents[2]
        scope = json.loads((root / "lean/verification-scope.json").read_text())["ed25519_fe_freeze_equal"]
        self.assertEqual(ED25519_FE_FREEZE.claims, {
            target: {"profile": entry["abi"], "theorems": entry["theorems"]}
            for target, entry in scope["targets"].items()
        })
        self.assertEqual(set(ED25519_FE_FREEZE.claims), {
            "linux-arm64", "linux-riscv64", "linux-x86_64", "macos-arm64",
            "macos-x86_64", "windows-arm64", "windows-x86_64",
            "linux-arm64-sha", "linux-x86_64-sha", "macos-arm64-sha", "macos-x86_64-sha",
            "windows-arm64-sha", "windows-x86_64-sha",
        })
        claims = {target: set(claim["theorems"]) for target, claim in ED25519_FE_FREEZE.claims.items()}
        self.assertTrue(all(functions == {"crypto_ed25519_fe_freeze"} for functions in claims.values()))
        graph = {"crypto_ed25519_fe_freeze": {"crypto_ed25519_public_key"}, "crypto_ed25519_fe_sub": {"crypto_ed25519_public_key"}}
        graphs = {isa: graph for isa, _ in ISAS}
        roles = {"crypto_ed25519_public_key": "L2"}
        with TemporaryDirectory() as tmp:
            results = Path(tmp)
            for target in claims:
                (results / f"results-{target}.txt").write_text("FUNCTION crypto_ed25519_public_key PASS\n")
            add = table("crypto_ed25519_fe_freeze", "L0", results, graphs, roles, ed25519_fe_freeze_claims=claims)
            self.assertIn("| ARM64 | ✅ | ✅ | ✅ | ✅ |", add)
            sub = table("crypto_ed25519_fe_sub", "L0", results, graphs, roles, ed25519_fe_freeze_claims=claims)
            self.assertIn("| ARM64 | ✅ | ✅ | ✅ |  |", sub)
            (results / "results-windows-arm64.txt").unlink()
            add = table("crypto_ed25519_fe_freeze", "L0", results, graphs, roles, ed25519_fe_freeze_claims=claims)
            self.assertIn("| ARM64 | ✅ |  | ✅ |  |", add)

    def test_artifact_profiles_fail_closed(self):
        expected = {key: {} for key in ED25519_FE_FREEZE.claims}
        with patch("check_ed25519_fe_freeze_linked_images.check", return_value=expected):
            self.assertEqual(check_ed25519_fe_freeze_artifacts(Path("build"), "nm", Path(".")), expected)
        for broken in ({k: v for k, v in expected.items() if k != "linux-arm64-sha"},
                       {**expected, "unexpected": {}}):
            with patch("check_ed25519_fe_freeze_linked_images.check", return_value=broken):
                with self.assertRaisesRegex(ValueError, "seven baseline and six accelerated"):
                    check_ed25519_fe_freeze_artifacts(Path("build"), "nm", Path("."))

    def test_results_normalization_requires_every_documented_table(self):
        root = Path(__file__).resolve().parents[2]
        body = (root / ED25519_FE_FREEZE.documentation).read_text()
        with TemporaryDirectory() as tmp:
            root = Path(tmp)
            doc = root / ED25519_FE_FREEZE.documentation
            doc.parent.mkdir(parents=True)
            doc.write_text(body)
            original = source_digest(root, doc, ED25519_FE_FREEZE)
            doc.write_text(body.replace("| ARM64 |  |  |  |  |", "| ARM64 | ✅ |  |  |  |", 1))
            self.assertEqual(source_digest(root, doc, ED25519_FE_FREEZE), original)
            doc.write_text(body.replace("### `crypto_ed25519_fe_sub`", "### `missing`"))
            with self.assertRaisesRegex(ValueError, "unrecognized ed25519-fe-freeze Results content"):
                source_digest(root, doc, ED25519_FE_FREEZE)


if __name__ == "__main__":
    unittest.main()
