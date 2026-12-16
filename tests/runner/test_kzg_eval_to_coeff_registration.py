#!/usr/bin/env python3
"""Check that the KZG evaluation to coefficients proof has the expected profile coverage."""

import json
from pathlib import Path
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parent))
from hmac_equal import KZG_EVAL_TO_COEFF, expected_statement
from hmac_equal import MODULAR_PROOFS, validate_kzg_eval_to_coeff_requirements

ROOT = Path(__file__).resolve().parents[2]
LEAF = "crypto_kzg_eval_to_coeff"


class KzgEvalToCoeffRegistrationTests(unittest.TestCase):
    def test_ci_runs_the_registered_proof(self):
        ci = (ROOT / ".github/workflows/ci.yml").read_text()
        job = ci.split("  kzg-eval-to-coeff-proofs:\n", 1)[1].split("\n  kzg-fft-proofs:", 1)[0]
        self.assertIn("tests/runner/check_kzg_eval_to_coeff_supporting_proofs.sh", job)
        results_needs = next(line for line in ci.splitlines() if line.startswith("    needs: [supporting-proofs,"))
        self.assertEqual(results_needs.count("kzg-eval-to-coeff-proofs"), 1)
        self.assertIn("hmac_equal.py check --kzg-eval-to-coeff", job)
        self.assertIn("vars.KZG_EVAL_TO_COEFF_EXPECTED_MANIFEST_B64", job)
        self.assertIn("vars.KZG_EVAL_TO_COEFF_EXPECTED_MANIFEST_SHA256", job)
        self.assertNotIn("if: vars.KZG_EVAL_TO_COEFF_EXPECTED_MANIFEST", job)
        pins = (ROOT / ".github/workflows/arm64-equal-pin.yml").read_text()
        self.assertNotIn("if: vars.KZG_EVAL_TO_COEFF_EXPECTED_MANIFEST", pins)
        self.assertIn("hmac_equal.py verify --kzg-eval-to-coeff", pins)
        self.assertIn("name: kzg-eval-to-coeff-equal-checked", pins)

    def test_claim_matches_scope(self):
        scope = json.loads((ROOT / "lean/verification-scope.json").read_text())["kzg_eval_to_coeff_equal"]
        self.assertEqual(KZG_EVAL_TO_COEFF.claims, {
            target: {"profile": entry["abi"], "theorems": entry["theorems"]}
            for target, entry in scope["targets"].items()
        })
        self.assertEqual(len(KZG_EVAL_TO_COEFF.claims), 13)
        for target in scope["targets"].values():
            self.assertEqual(target["entries"], [LEAF])
            self.assertTrue(all((ROOT / path).is_file() for path in target["statement_modules"].values()))
        statement = expected_statement(KZG_EVAL_TO_COEFF)
        self.assertEqual(statement.count("kzg_eval_to_coeff.equal"), 4)
        self.assertIn("polynomialEvalToCoeff (poly.map decodeValue).toArray", statement)
        self.assertIn("SailExecution c env es out", statement)
        self.assertEqual(len(KZG_EVAL_TO_COEFF.targets), 7)
        self.assertEqual(KZG_EVAL_TO_COEFF.functions, (LEAF,))
        self.assertIs(MODULAR_PROOFS["kzg-eval-to-coeff"], KZG_EVAL_TO_COEFF)
        validate_kzg_eval_to_coeff_requirements(ROOT, KZG_EVAL_TO_COEFF)
        for claim in KZG_EVAL_TO_COEFF.theorems:
            self.assertTrue(claim.endswith(".kzg_eval_to_coeff.equal"))
        self.assertEqual(len(KZG_EVAL_TO_COEFF.theorems), 3)


if __name__ == "__main__":
    unittest.main()
