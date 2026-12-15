#!/usr/bin/env python3
"""Check that the KZG batch inverse proof has the expected profile coverage."""

import json
from pathlib import Path
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parent))
from hmac_equal import KZG_BATCH_INVERSE, expected_statement
from hmac_equal import MODULAR_PROOFS, validate_kzg_batch_inverse_requirements

ROOT = Path(__file__).resolve().parents[2]
LEAF = "crypto_kzg_batch_inverse"


class KzgBatchInverseRegistrationTests(unittest.TestCase):
    def test_ci_runs_the_registered_proof(self):
        ci = (ROOT / ".github/workflows/ci.yml").read_text()
        job = ci.split("  kzg-batch-inverse-proofs:\n", 1)[1].split("\n  bls-key-cache-fill-proofs:", 1)[0]
        self.assertIn("tests/runner/check_kzg_batch_inverse_supporting_proofs.sh", job)
        results_needs = next(line for line in ci.splitlines() if line.startswith("    needs: [supporting-proofs,"))
        self.assertEqual(results_needs.count("kzg-batch-inverse-proofs"), 1)
        self.assertIn("hmac_equal.py check --kzg-batch-inverse", job)
        self.assertIn("vars.KZG_BATCH_INVERSE_EXPECTED_MANIFEST_B64", job)
        self.assertIn("vars.KZG_BATCH_INVERSE_EXPECTED_MANIFEST_SHA256", job)
        self.assertNotIn("if: vars.KZG_BATCH_INVERSE_EXPECTED_MANIFEST", job)
        pins = (ROOT / ".github/workflows/arm64-equal-pin.yml").read_text()
        self.assertNotIn("if: vars.KZG_BATCH_INVERSE_EXPECTED_MANIFEST", pins)
        self.assertIn("hmac_equal.py verify --kzg-batch-inverse", pins)
        self.assertIn("name: kzg-batch-inverse-equal-checked", pins)

    def test_claim_matches_scope(self):
        scope = json.loads((ROOT / "lean/verification-scope.json").read_text())["kzg_batch_inverse_equal"]
        self.assertEqual(KZG_BATCH_INVERSE.claims, {
            target: {"profile": entry["abi"], "theorems": entry["theorems"]}
            for target, entry in scope["targets"].items()
        })
        self.assertEqual(len(KZG_BATCH_INVERSE.claims), 13)
        for target in scope["targets"].values():
            self.assertEqual(target["entries"], [LEAF])
            self.assertTrue(all((ROOT / path).is_file() for path in target["statement_modules"].values()))
        statement = expected_statement(KZG_BATCH_INVERSE)
        self.assertEqual(statement.count("kzg_batch_inverse.equal"), 3)
        self.assertIn("Fr.batchInverse (xs.map decodeValue).toArray", statement)
        self.assertIn("SailRun env.schedule", statement)
        self.assertEqual(len(KZG_BATCH_INVERSE.targets), 7)
        self.assertEqual(KZG_BATCH_INVERSE.functions, (LEAF,))
        self.assertIs(MODULAR_PROOFS["kzg-batch-inverse"], KZG_BATCH_INVERSE)
        validate_kzg_batch_inverse_requirements(ROOT, KZG_BATCH_INVERSE)
        for claim in KZG_BATCH_INVERSE.theorems:
            self.assertTrue(claim.endswith(".kzg_batch_inverse.equal"))
        self.assertEqual(len(KZG_BATCH_INVERSE.theorems), 3)


if __name__ == "__main__":
    unittest.main()
