#!/usr/bin/env python3
"""Check that the KZG evaluation proof has the expected profile coverage."""

import json
from pathlib import Path
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parent))
from hmac_equal import KZG_EVALUATE, expected_statement
from hmac_equal import MODULAR_PROOFS, validate_kzg_evaluate_requirements

ROOT = Path(__file__).resolve().parents[2]
LEAF = "crypto_kzg_evaluate"


class KzgEvaluateRegistrationTests(unittest.TestCase):
    def test_ci_runs_the_registered_proof(self):
        ci = (ROOT / ".github/workflows/ci.yml").read_text()
        job = ci.split("  kzg-evaluate-proofs:\n", 1)[1].split("\n  kzg-quotient-in-domain-proofs:", 1)[0]
        self.assertIn("tests/runner/check_kzg_evaluate_supporting_proofs.sh", job)
        results_needs = next(line for line in ci.splitlines() if line.startswith("    needs: [supporting-proofs,"))
        self.assertEqual(results_needs.count("kzg-evaluate-proofs"), 1)
        self.assertIn("hmac_equal.py check --kzg-evaluate", job)
        self.assertIn("vars.KZG_EVALUATE_EXPECTED_MANIFEST_B64", job)
        self.assertIn("vars.KZG_EVALUATE_EXPECTED_MANIFEST_SHA256", job)
        self.assertNotIn("if: vars.KZG_EVALUATE_EXPECTED_MANIFEST", job)
        pins = (ROOT / ".github/workflows/arm64-equal-pin.yml").read_text()
        self.assertNotIn("if: vars.KZG_EVALUATE_EXPECTED_MANIFEST", pins)
        self.assertIn("hmac_equal.py verify --kzg-evaluate", pins)
        self.assertIn("name: kzg-evaluate-equal-checked", pins)

    def test_claim_matches_scope(self):
        scope = json.loads((ROOT / "lean/verification-scope.json").read_text())["kzg_evaluate_equal"]
        self.assertEqual(KZG_EVALUATE.claims, {
            target: {"profile": entry["abi"], "theorems": entry["theorems"]}
            for target, entry in scope["targets"].items()
        })
        self.assertEqual(len(KZG_EVALUATE.claims), 13)
        for target in scope["targets"].values():
            self.assertEqual(target["entries"], [LEAF])
            self.assertTrue(all((ROOT / path).is_file() for path in target["statement_modules"].values()))
        statement = expected_statement(KZG_EVALUATE)
        self.assertEqual(statement.count("kzg_evaluate.equal"), 3)
        self.assertIn("evaluatePolynomialInEvaluationForm (poly.map decodeValue).toArray", statement)
        self.assertIn("SailRun c.cpu.pc env.schedule", statement)
        self.assertEqual(len(KZG_EVALUATE.targets), 7)
        self.assertEqual(KZG_EVALUATE.functions, (LEAF,))
        self.assertIs(MODULAR_PROOFS["kzg-evaluate"], KZG_EVALUATE)
        validate_kzg_evaluate_requirements(ROOT, KZG_EVALUATE)
        for claim in KZG_EVALUATE.theorems:
            self.assertTrue(claim.endswith(".kzg_evaluate.equal"))
        self.assertEqual(len(KZG_EVALUATE.theorems), 3)


if __name__ == "__main__":
    unittest.main()
