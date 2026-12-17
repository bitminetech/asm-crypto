#!/usr/bin/env python3
"""Check that the KZG G1 linear combination proof has the expected profile coverage."""

import json
from pathlib import Path
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parent))
from hmac_equal import KZG_G1_LINCOMB, expected_statement
from hmac_equal import MODULAR_PROOFS, validate_kzg_g1_lincomb_requirements

ROOT = Path(__file__).resolve().parents[2]
LEAF = "crypto_kzg_g1_lincomb"


class KzgG1LincombRegistrationTests(unittest.TestCase):
    def test_ci_runs_the_registered_proof(self):
        ci = (ROOT / ".github/workflows/ci.yml").read_text()
        job = ci.split("  kzg-g1-lincomb-proofs:\n", 1)[1].split("\n  kzg-g1-fft-proofs:", 1)[0]
        self.assertIn("tests/runner/check_kzg_g1_lincomb_supporting_proofs.sh", job)
        results_needs = next(line for line in ci.splitlines() if line.startswith("    needs: [supporting-proofs,"))
        self.assertEqual(results_needs.count("kzg-g1-lincomb-proofs"), 1)
        self.assertIn("hmac_equal.py check --kzg-g1-lincomb", job)
        self.assertIn("vars.KZG_G1_LINCOMB_EXPECTED_MANIFEST_B64", job)
        self.assertIn("vars.KZG_G1_LINCOMB_EXPECTED_MANIFEST_SHA256", job)
        self.assertNotIn("if: vars.KZG_G1_LINCOMB_EXPECTED_MANIFEST", job)
        pins = (ROOT / ".github/workflows/arm64-equal-pin.yml").read_text()
        self.assertNotIn("if: vars.KZG_G1_LINCOMB_EXPECTED_MANIFEST", pins)
        self.assertIn("hmac_equal.py verify --kzg-g1-lincomb", pins)
        self.assertIn("name: kzg-g1-lincomb-equal-checked", pins)

    def test_claim_matches_scope(self):
        scope = json.loads((ROOT / "lean/verification-scope.json").read_text())["kzg_g1_lincomb_equal"]
        self.assertEqual(KZG_G1_LINCOMB.claims, {
            target: {"profile": entry["abi"], "theorems": entry["theorems"]}
            for target, entry in scope["targets"].items()
        })
        self.assertEqual(len(KZG_G1_LINCOMB.claims), 13)
        for target in scope["targets"].values():
            self.assertEqual(target["entries"], [LEAF])
            self.assertTrue(all((ROOT / path).is_file() for path in target["statement_modules"].values()))
        statement = expected_statement(KZG_G1_LINCOMB)
        self.assertEqual(statement.count("kzg_g1_lincomb.equal"), 3)
        self.assertIn("g1LincombPoints (r.src m).toArray (r.xs m).toArray", statement)
        self.assertIn("SailRun c.cpu env.schedule", statement)
        self.assertEqual(len(KZG_G1_LINCOMB.targets), 7)
        self.assertEqual(KZG_G1_LINCOMB.functions, (LEAF,))
        self.assertIs(MODULAR_PROOFS["kzg-g1-lincomb"], KZG_G1_LINCOMB)
        validate_kzg_g1_lincomb_requirements(ROOT, KZG_G1_LINCOMB)
        for claim in KZG_G1_LINCOMB.theorems:
            self.assertTrue(claim.endswith(".kzg_g1_lincomb.equal"))
        self.assertEqual(len(KZG_G1_LINCOMB.theorems), 3)


if __name__ == "__main__":
    unittest.main()
