#!/usr/bin/env python3
"""Check that the KZG FK20 proof has the expected profile coverage."""

import json
from pathlib import Path
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parent))
from hmac_equal import KZG_FK20, expected_statement, source_digest
from hmac_equal import MODULAR_PROOFS, validate_kzg_fk20_requirements

ROOT = Path(__file__).resolve().parents[2]
LEAF = "crypto_kzg_fk20"


class KzgFk20RegistrationTests(unittest.TestCase):
    def test_ci_runs_the_registered_proof(self):
        ci = (ROOT / ".github/workflows/ci.yml").read_text()
        job = ci.split("  kzg-fk20-proofs:\n", 1)[1].split("\n  kzg-proof-impl-proofs:", 1)[0]
        self.assertIn("tests/runner/check_kzg_fk20_supporting_proofs.sh", job)
        results_needs = next(line for line in ci.splitlines() if line.startswith("    needs: [supporting-proofs,"))
        self.assertEqual(results_needs.count("kzg-fk20-proofs"), 1)
        self.assertIn("hmac_equal.py check --kzg-fk20", job)
        self.assertIn("vars.KZG_FK20_EXPECTED_MANIFEST_B64", job)
        self.assertIn("vars.KZG_FK20_EXPECTED_MANIFEST_SHA256", job)
        self.assertNotIn("if: vars.KZG_FK20_EXPECTED_MANIFEST", job)
        pins = (ROOT / ".github/workflows/arm64-equal-pin.yml").read_text()
        self.assertNotIn("if: vars.KZG_FK20_EXPECTED_MANIFEST", pins)
        self.assertIn("hmac_equal.py verify --kzg-fk20", pins)
        self.assertIn("name: kzg-fk20-equal-checked", pins)

    def test_documentation_pin(self):
        proof = KZG_FK20
        digest = source_digest(ROOT, ROOT / proof.documentation, proof)
        self.assertRegex(digest, r"^[0-9a-f]{64}$")

    def test_claim_matches_scope(self):
        scope = json.loads((ROOT / "lean/verification-scope.json").read_text())["kzg_fk20_equal"]
        self.assertEqual(KZG_FK20.claims, {
            target: {"profile": entry["abi"], "theorems": entry["theorems"]}
            for target, entry in scope["targets"].items()
        })
        self.assertEqual(len(KZG_FK20.claims), 13)
        for target in scope["targets"].values():
            self.assertEqual(target["entries"], [LEAF])
            self.assertTrue(all((ROOT / path).is_file() for path in target["statement_modules"].values()))
        statement = expected_statement(KZG_FK20)
        self.assertEqual(statement.count("kzg_fk20.equal"), 3)
        self.assertIn("computeCellsAndKzgProofsPolynomialcoeff st x.toArray", statement)
        self.assertIn("Session.FinalPath env.ambient front.length", statement)
        self.assertEqual(len(KZG_FK20.targets), 7)
        self.assertEqual(KZG_FK20.functions, (LEAF,))
        self.assertIs(MODULAR_PROOFS["kzg-fk20"], KZG_FK20)
        validate_kzg_fk20_requirements(ROOT, KZG_FK20)
        for claim in KZG_FK20.theorems:
            self.assertTrue(claim.endswith(".kzg_fk20.equal"))
        self.assertEqual(len(KZG_FK20.theorems), 3)


if __name__ == "__main__":
    unittest.main()
