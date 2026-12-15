#!/usr/bin/env python3
"""Check that the BLS bls-key-cache-fill proof has the expected profile coverage."""

import json
from pathlib import Path
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parent))
from hmac_equal import BLS_KEY_CACHE_FILL, expected_statement
from hmac_equal import MODULAR_PROOFS, validate_bls_key_cache_fill_requirements

ROOT = Path(__file__).resolve().parents[2]
LEAF = "crypto_bls_key_cache_fill"


class BlsKeyCacheFillRegistrationTests(unittest.TestCase):
    def test_ci_runs_the_registered_proof(self):
        ci = (ROOT / ".github/workflows/ci.yml").read_text()
        job = ci.split("  bls-key-cache-fill-proofs:\n", 1)[1].split("\n  bls-eth-aggregate-pubkeys-proofs:", 1)[0]
        self.assertIn("tests/runner/check_bls_key_cache_fill_supporting_proofs.sh", job)
        results_needs = next(line for line in ci.splitlines() if line.startswith("    needs: [supporting-proofs,"))
        self.assertEqual(results_needs.count("bls-key-cache-fill-proofs"), 1)
        self.assertIn("hmac_equal.py check --bls-key-cache-fill", job)
        self.assertIn("vars.BLS_KEY_CACHE_FILL_EXPECTED_MANIFEST_B64", job)
        self.assertIn("vars.BLS_KEY_CACHE_FILL_EXPECTED_MANIFEST_SHA256", job)
        self.assertNotIn("if: vars.BLS_KEY_CACHE_FILL_EXPECTED_MANIFEST", job)
        pins = (ROOT / ".github/workflows/arm64-equal-pin.yml").read_text()
        self.assertNotIn("if: vars.BLS_KEY_CACHE_FILL_EXPECTED_MANIFEST", pins)
        self.assertIn("hmac_equal.py verify --bls-key-cache-fill", pins)
        self.assertIn("name: bls-key-cache-fill-equal-checked", pins)

    def test_claim_matches_scope(self):
        scope = json.loads((ROOT / "lean/verification-scope.json").read_text())["bls_key_cache_fill_equal"]
        self.assertEqual(BLS_KEY_CACHE_FILL.claims, {
            target: {"profile": entry["abi"], "theorems": entry["theorems"]}
            for target, entry in scope["targets"].items()
        })
        self.assertEqual(len(BLS_KEY_CACHE_FILL.claims), 13)
        for target in scope["targets"].values():
            self.assertEqual(target["entries"], [LEAF])
            self.assertTrue(all((ROOT / path).is_file() for path in target["statement_modules"].values()))
        statement = expected_statement(BLS_KEY_CACHE_FILL)
        self.assertEqual(statement.count("bls_key_cache_fill.equal"), 3)
        self.assertIn("G1.keyValidatePoint k", statement)
        self.assertIn("NativeRun env.schedule", statement)
        self.assertEqual(len(BLS_KEY_CACHE_FILL.targets), 7)
        self.assertEqual(BLS_KEY_CACHE_FILL.functions, (LEAF,))
        self.assertIs(MODULAR_PROOFS["bls-key-cache-fill"], BLS_KEY_CACHE_FILL)
        validate_bls_key_cache_fill_requirements(ROOT, BLS_KEY_CACHE_FILL)
        for claim in BLS_KEY_CACHE_FILL.theorems:
            self.assertTrue(claim.endswith(".bls_key_cache_fill.equal"))
        self.assertEqual(len(BLS_KEY_CACHE_FILL.theorems), 3)


if __name__ == "__main__":
    unittest.main()
