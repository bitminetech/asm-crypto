#!/usr/bin/env python3
"""Check that the KZG proof implementation proof has the expected profile coverage."""

import json
from pathlib import Path
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parent))
from hmac_equal import KZG_PROOF_IMPL, expected_statement
from hmac_equal import MODULAR_PROOFS, validate_kzg_proof_impl_requirements

ROOT = Path(__file__).resolve().parents[2]
LEAF = "crypto_kzg_proof_impl"


class KzgProofImplRegistrationTests(unittest.TestCase):
    def test_ci_runs_the_registered_proof(self):
        ci = (ROOT / ".github/workflows/ci.yml").read_text()
        job = ci.split("  kzg-proof-impl-proofs:\n", 1)[1].split("\n  kzg-evaluate-proofs:", 1)[0]
        self.assertIn("tests/runner/check_kzg_proof_impl_supporting_proofs.sh", job)
        results_needs = next(line for line in ci.splitlines() if line.startswith("    needs: [supporting-proofs,"))
        self.assertEqual(results_needs.count("kzg-proof-impl-proofs"), 1)
        self.assertIn("hmac_equal.py check --kzg-proof-impl", job)
        self.assertIn("vars.KZG_PROOF_IMPL_EXPECTED_MANIFEST_B64", job)
        self.assertIn("vars.KZG_PROOF_IMPL_EXPECTED_MANIFEST_SHA256", job)
        self.assertNotIn("if: vars.KZG_PROOF_IMPL_EXPECTED_MANIFEST", job)
        pins = (ROOT / ".github/workflows/arm64-equal-pin.yml").read_text()
        self.assertNotIn("if: vars.KZG_PROOF_IMPL_EXPECTED_MANIFEST", pins)
        self.assertIn("hmac_equal.py verify --kzg-proof-impl", pins)
        self.assertIn("name: kzg-proof-impl-equal-checked", pins)

    def test_claim_matches_scope(self):
        scope = json.loads((ROOT / "lean/verification-scope.json").read_text())["kzg_proof_impl_equal"]
        self.assertEqual(KZG_PROOF_IMPL.claims, {
            target: {"profile": entry["abi"], "theorems": entry["theorems"]}
            for target, entry in scope["targets"].items()
        })
        self.assertEqual(len(KZG_PROOF_IMPL.claims), 13)
        for target in scope["targets"].values():
            self.assertEqual(target["entries"], [LEAF])
            self.assertTrue(all((ROOT / path).is_file() for path in target["statement_modules"].values()))
        statement = expected_statement(KZG_PROOF_IMPL)
        self.assertEqual(statement.count("kzg_proof_impl.equal"), 3)
        self.assertIn("computeKzgProofImpl st poly z", statement)
        self.assertIn("SailRun c.ctx.base env.schedule body.length", statement)
        self.assertEqual(len(KZG_PROOF_IMPL.targets), 7)
        self.assertEqual(KZG_PROOF_IMPL.functions, (LEAF,))
        self.assertIs(MODULAR_PROOFS["kzg-proof-impl"], KZG_PROOF_IMPL)
        validate_kzg_proof_impl_requirements(ROOT, KZG_PROOF_IMPL)
        for claim in KZG_PROOF_IMPL.theorems:
            self.assertTrue(claim.endswith(".kzg_proof_impl.equal"))
        self.assertEqual(len(KZG_PROOF_IMPL.theorems), 3)


if __name__ == "__main__":
    unittest.main()
