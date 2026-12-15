#!/usr/bin/env python3
"""Check that the BLS bls-aggregate-keys proof has the expected profile coverage."""

import json
from pathlib import Path
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parent))
from hmac_equal import BLS_AGGREGATE_KEYS, expected_statement
from hmac_equal import MODULAR_PROOFS, validate_bls_aggregate_keys_requirements

ROOT = Path(__file__).resolve().parents[2]
LEAF = "crypto_bls_aggregate_keys"


class BlsAggregateKeysRegistrationTests(unittest.TestCase):
    def test_ci_runs_the_registered_proof(self):
        ci = (ROOT / ".github/workflows/ci.yml").read_text()
        job = ci.split("  bls-aggregate-keys-proofs:\n", 1)[1].split("\n  bls-sk-to-pk-proofs:", 1)[0]
        self.assertIn("tests/runner/check_bls_aggregate_keys_supporting_proofs.sh", job)
        results_needs = next(line for line in ci.splitlines() if line.startswith("    needs: [supporting-proofs,"))
        self.assertEqual(results_needs.count("bls-aggregate-keys-proofs"), 1)
        self.assertIn("hmac_equal.py check --bls-aggregate-keys", job)
        self.assertIn("vars.BLS_AGGREGATE_KEYS_EXPECTED_MANIFEST_B64", job)
        self.assertIn("vars.BLS_AGGREGATE_KEYS_EXPECTED_MANIFEST_SHA256", job)
        self.assertNotIn("if: vars.BLS_AGGREGATE_KEYS_EXPECTED_MANIFEST", job)
        pins = (ROOT / ".github/workflows/arm64-equal-pin.yml").read_text()
        self.assertNotIn("if: vars.BLS_AGGREGATE_KEYS_EXPECTED_MANIFEST", pins)
        self.assertIn("hmac_equal.py verify --bls-aggregate-keys", pins)
        self.assertIn("name: bls-aggregate-keys-equal-checked", pins)

    def test_claim_matches_scope(self):
        scope = json.loads((ROOT / "lean/verification-scope.json").read_text())["bls_aggregate_keys_equal"]
        self.assertEqual(BLS_AGGREGATE_KEYS.claims, {
            target: {"profile": entry["abi"], "theorems": entry["theorems"]}
            for target, entry in scope["targets"].items()
        })
        self.assertEqual(len(BLS_AGGREGATE_KEYS.claims), 13)
        for target in scope["targets"].values():
            self.assertEqual(target["entries"], [LEAF])
            self.assertTrue(all((ROOT / path).is_file() for path in target["statement_modules"].values()))
        statement = expected_statement(BLS_AGGREGATE_KEYS)
        self.assertEqual(statement.count("bls_aggregate_keys.equal"), 3)
        self.assertIn("aggregatePubkeyPoint ks.toArray", statement)
        self.assertIn("NativeRun env.schedule", statement)
        self.assertEqual(len(BLS_AGGREGATE_KEYS.targets), 7)
        self.assertEqual(BLS_AGGREGATE_KEYS.functions, (LEAF,))
        self.assertIs(MODULAR_PROOFS["bls-aggregate-keys"], BLS_AGGREGATE_KEYS)
        validate_bls_aggregate_keys_requirements(ROOT, BLS_AGGREGATE_KEYS)
        for claim in BLS_AGGREGATE_KEYS.theorems:
            self.assertTrue(claim.endswith(".bls_aggregate_keys.equal"))
        self.assertEqual(len(BLS_AGGREGATE_KEYS.theorems), 3)


if __name__ == "__main__":
    unittest.main()
