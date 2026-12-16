#!/usr/bin/env python3
"""Check that the KZG interpolation proof has the expected profile coverage."""

import json
from pathlib import Path
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parent))
from hmac_equal import KZG_INTERPOLATE, expected_statement
from hmac_equal import MODULAR_PROOFS, validate_kzg_interpolate_requirements

ROOT = Path(__file__).resolve().parents[2]
LEAF = "crypto_kzg_interpolate"


class KzgInterpolateRegistrationTests(unittest.TestCase):
    def test_ci_runs_the_registered_proof(self):
        ci = (ROOT / ".github/workflows/ci.yml").read_text()
        job = ci.split("  kzg-interpolate-proofs:\n", 1)[1].split("\n  kzg-compute-cells-proofs:", 1)[0]
        self.assertIn("tests/runner/check_kzg_interpolate_supporting_proofs.sh", job)
        results_needs = next(line for line in ci.splitlines() if line.startswith("    needs: [supporting-proofs,"))
        self.assertEqual(results_needs.count("kzg-interpolate-proofs"), 1)
        self.assertIn("hmac_equal.py check --kzg-interpolate", job)
        self.assertIn("vars.KZG_INTERPOLATE_EXPECTED_MANIFEST_B64", job)
        self.assertIn("vars.KZG_INTERPOLATE_EXPECTED_MANIFEST_SHA256", job)
        self.assertNotIn("if: vars.KZG_INTERPOLATE_EXPECTED_MANIFEST", job)
        pins = (ROOT / ".github/workflows/arm64-equal-pin.yml").read_text()
        self.assertNotIn("if: vars.KZG_INTERPOLATE_EXPECTED_MANIFEST", pins)
        self.assertIn("hmac_equal.py verify --kzg-interpolate", pins)
        self.assertIn("name: kzg-interpolate-equal-checked", pins)

    def test_claim_matches_scope(self):
        scope = json.loads((ROOT / "lean/verification-scope.json").read_text())["kzg_interpolate_equal"]
        self.assertEqual(KZG_INTERPOLATE.claims, {
            target: {"profile": entry["abi"], "theorems": entry["theorems"]}
            for target, entry in scope["targets"].items()
        })
        self.assertEqual(len(KZG_INTERPOLATE.claims), 13)
        for target in scope["targets"].values():
            self.assertEqual(target["entries"], [LEAF])
            self.assertTrue(all((ROOT / path).is_file() for path in target["statement_modules"].values()))
        statement = expected_statement(KZG_INTERPOLATE)
        self.assertEqual(statement.count("kzg_interpolate.equal"), 4)
        self.assertIn("interpolateCosetEvals (decodeValue h)", statement)
        self.assertIn("Execution c env es out", statement)
        self.assertEqual(len(KZG_INTERPOLATE.targets), 7)
        self.assertEqual(KZG_INTERPOLATE.functions, (LEAF,))
        self.assertIs(MODULAR_PROOFS["kzg-interpolate"], KZG_INTERPOLATE)
        validate_kzg_interpolate_requirements(ROOT, KZG_INTERPOLATE)
        for claim in KZG_INTERPOLATE.theorems:
            self.assertTrue(claim.endswith(".kzg_interpolate.equal"))
        self.assertEqual(len(KZG_INTERPOLATE.theorems), 3)


if __name__ == "__main__":
    unittest.main()
