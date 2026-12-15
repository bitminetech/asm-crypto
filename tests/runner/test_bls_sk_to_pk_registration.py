#!/usr/bin/env python3
"""Check that the BLS bls-sk-to-pk proof has the expected profile coverage."""

import json
from pathlib import Path
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parent))
from hmac_equal import BLS_SK_TO_PK, expected_statement
from hmac_equal import MODULAR_PROOFS, validate_bls_sk_to_pk_requirements

ROOT = Path(__file__).resolve().parents[2]
LEAF = "crypto_bls_sk_to_pk"


class BlsSkToPkRegistrationTests(unittest.TestCase):
    def test_ci_runs_the_registered_proof(self):
        ci = (ROOT / ".github/workflows/ci.yml").read_text()
        job = ci.split("  bls-sk-to-pk-proofs:\n", 1)[1].split("\n  bls-iso-map-g2-proofs:", 1)[0]
        self.assertIn("tests/runner/check_bls_sk_to_pk_supporting_proofs.sh", job)
        results_needs = next(line for line in ci.splitlines() if line.startswith("    needs: [supporting-proofs,"))
        self.assertEqual(results_needs.count("bls-sk-to-pk-proofs"), 1)
        self.assertIn("hmac_equal.py check --bls-sk-to-pk", job)
        self.assertIn("vars.BLS_SK_TO_PK_EXPECTED_MANIFEST_B64", job)
        self.assertIn("vars.BLS_SK_TO_PK_EXPECTED_MANIFEST_SHA256", job)
        self.assertNotIn("if: vars.BLS_SK_TO_PK_EXPECTED_MANIFEST", job)
        pins = (ROOT / ".github/workflows/arm64-equal-pin.yml").read_text()
        self.assertNotIn("if: vars.BLS_SK_TO_PK_EXPECTED_MANIFEST", pins)
        self.assertIn("hmac_equal.py verify --bls-sk-to-pk", pins)
        self.assertIn("name: bls-sk-to-pk-equal-checked", pins)

    def test_claim_matches_scope(self):
        scope = json.loads((ROOT / "lean/verification-scope.json").read_text())["bls_sk_to_pk_equal"]
        self.assertEqual(BLS_SK_TO_PK.claims, {
            target: {"profile": entry["abi"], "theorems": entry["theorems"]}
            for target, entry in scope["targets"].items()
        })
        self.assertEqual(len(BLS_SK_TO_PK.claims), 13)
        for target in scope["targets"].values():
            self.assertEqual(target["entries"], [LEAF])
            self.assertTrue(all((ROOT / path).is_file() for path in target["statement_modules"].values()))
        statement = expected_statement(BLS_SK_TO_PK)
        self.assertEqual(statement.count("bls_sk_to_pk.equal"), 4)
        self.assertIn("SecretKey.fromBytes (packBytes k)).toOption.map skToPk", statement)
        self.assertIn("SailRun env.schedule", statement)
        self.assertEqual(len(BLS_SK_TO_PK.targets), 7)
        self.assertEqual(BLS_SK_TO_PK.functions, (LEAF,))
        self.assertIs(MODULAR_PROOFS["bls-sk-to-pk"], BLS_SK_TO_PK)
        validate_bls_sk_to_pk_requirements(ROOT, BLS_SK_TO_PK)
        for claim in BLS_SK_TO_PK.theorems:
            self.assertTrue(claim.endswith(".bls_sk_to_pk.equal"))
        self.assertEqual(len(BLS_SK_TO_PK.theorems), 4)


if __name__ == "__main__":
    unittest.main()
