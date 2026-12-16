#!/usr/bin/env python3
"""Check that the KZG in-domain quotient proof has the expected profile coverage."""

import json
from pathlib import Path
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parent))
from hmac_equal import KZG_QUOTIENT_IN_DOMAIN, expected_statement
from hmac_equal import MODULAR_PROOFS, validate_kzg_quotient_in_domain_requirements

ROOT = Path(__file__).resolve().parents[2]
LEAF = "crypto_kzg_quotient_in_domain"


class KzgQuotientInDomainRegistrationTests(unittest.TestCase):
    def test_ci_runs_the_registered_proof(self):
        ci = (ROOT / ".github/workflows/ci.yml").read_text()
        job = ci.split("  kzg-quotient-in-domain-proofs:\n", 1)[1].split("\n  kzg-batch-inverse-proofs:", 1)[0]
        self.assertIn("tests/runner/check_kzg_quotient_in_domain_supporting_proofs.sh", job)
        results_needs = next(line for line in ci.splitlines() if line.startswith("    needs: [supporting-proofs,"))
        self.assertEqual(results_needs.count("kzg-quotient-in-domain-proofs"), 1)
        self.assertIn("hmac_equal.py check --kzg-quotient-in-domain", job)
        self.assertIn("vars.KZG_QUOTIENT_IN_DOMAIN_EXPECTED_MANIFEST_B64", job)
        self.assertIn("vars.KZG_QUOTIENT_IN_DOMAIN_EXPECTED_MANIFEST_SHA256", job)
        self.assertNotIn("if: vars.KZG_QUOTIENT_IN_DOMAIN_EXPECTED_MANIFEST", job)
        pins = (ROOT / ".github/workflows/arm64-equal-pin.yml").read_text()
        self.assertNotIn("if: vars.KZG_QUOTIENT_IN_DOMAIN_EXPECTED_MANIFEST", pins)
        self.assertIn("hmac_equal.py verify --kzg-quotient-in-domain", pins)
        self.assertIn("name: kzg-quotient-in-domain-equal-checked", pins)

    def test_claim_matches_scope(self):
        scope = json.loads((ROOT / "lean/verification-scope.json").read_text())["kzg_quotient_in_domain_equal"]
        self.assertEqual(KZG_QUOTIENT_IN_DOMAIN.claims, {
            target: {"profile": entry["abi"], "theorems": entry["theorems"]}
            for target, entry in scope["targets"].items()
        })
        self.assertEqual(len(KZG_QUOTIENT_IN_DOMAIN.claims), 13)
        for target in scope["targets"].values():
            self.assertEqual(target["entries"], [LEAF])
            self.assertTrue(all((ROOT / path).is_file() for path in target["statement_modules"].values()))
        statement = expected_statement(KZG_QUOTIENT_IN_DOMAIN)
        self.assertEqual(statement.count("kzg_quotient_in_domain.equal"), 3)
        self.assertIn("computeQuotientEvalWithinDomain (decodeValue z)", statement)
        self.assertIn("SailRun c.cpu.pc env.schedule", statement)
        self.assertEqual(len(KZG_QUOTIENT_IN_DOMAIN.targets), 7)
        self.assertEqual(KZG_QUOTIENT_IN_DOMAIN.functions, (LEAF,))
        self.assertIs(MODULAR_PROOFS["kzg-quotient-in-domain"], KZG_QUOTIENT_IN_DOMAIN)
        validate_kzg_quotient_in_domain_requirements(ROOT, KZG_QUOTIENT_IN_DOMAIN)
        for claim in KZG_QUOTIENT_IN_DOMAIN.theorems:
            self.assertTrue(claim.endswith(".kzg_quotient_in_domain.equal"))
        self.assertEqual(len(KZG_QUOTIENT_IN_DOMAIN.theorems), 3)


if __name__ == "__main__":
    unittest.main()
