#!/usr/bin/env python3
"""Ensure only checked platform results for domain setup authorize its equality cell."""

import json
from pathlib import Path
import sys
from tempfile import TemporaryDirectory
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parent))
from hmac_equal import KZG_DOMAIN, expected_statement
from tick_tables import ISAS, table

ROOT = Path(__file__).resolve().parents[2]
DOMAIN = "crypto_kzg_domain"
ROOTS = "crypto_kzg_roots_of_unity"
REVERSAL = "crypto_kzg_bit_reversal"
CALLER = "crypto_kzg_compute_proof"


class KzgDomainRegistrationTests(unittest.TestCase):
    def test_workflow_uses_its_own_support_and_receipt(self):
        ci = (ROOT / ".github/workflows/ci.yml").read_text()
        self.assertEqual(ci.count("  kzg-domain-proofs:\n"), 1)
        self.assertEqual(ci.count("  kzg-fr-pow-proofs:\n"), 1)
        job = ci.split("  kzg-domain-proofs:\n", 1)[1].split("\n  kzg-fr-to-bytes-proofs:", 1)[0]
        self.assertIn("tests/runner/check_kzg_domain_supporting_proofs.sh", job)
        self.assertIn("hmac_equal.py check --kzg-domain", job)
        self.assertIn("vars.KZG_DOMAIN_EXPECTED_MANIFEST_B64", job)
        self.assertIn("vars.KZG_DOMAIN_EXPECTED_MANIFEST_SHA256", job)
        pins = (ROOT / ".github/workflows/arm64-equal-pin.yml").read_text()
        self.assertIn("hmac_equal.py verify --kzg-domain", pins)
        self.assertIn("name: kzg-domain-equal-checked", pins)

    def test_scope_and_statement_only_claim_domain(self):
        scope = json.loads((ROOT / "lean/verification-scope.json").read_text())["kzg_domain_equal"]
        self.assertEqual(len(KZG_DOMAIN.claims), 7)
        self.assertEqual(KZG_DOMAIN.claims, {
            platform: {"profile": row["abi"], "theorems": row["theorems"]}
            for platform, row in scope["targets"].items()
        })
        for target in scope["targets"].values():
            self.assertEqual(target["entries"], [DOMAIN])
            self.assertTrue(all((ROOT / path).is_file() for path in target["statement_modules"].values()))
        for other in (ROOTS, REVERSAL):
            self.assertNotIn(other.removeprefix("crypto_"), expected_statement(KZG_DOMAIN))

    def test_sparse_receipt_requires_native_results(self):
        with TemporaryDirectory() as directory:
            results = Path(directory)
            for platform in KZG_DOMAIN.claims:
                (results / f"results-{platform}.txt").write_text(f"FUNCTION {CALLER} PASS\n")
            claims = {platform: set(row["theorems"]) for platform, row in KZG_DOMAIN.claims.items()}
            graphs = {isa: {DOMAIN: {CALLER}, ROOTS: {DOMAIN}, REVERSAL: {DOMAIN}} for isa, _ in ISAS}
            roles = {CALLER: "L2"}

            def row(symbol):
                return table(symbol, "L0", results, graphs, roles, kzg_domain_claims=claims)

            self.assertIn("| ARM64 | ✅ | ✅ | ✅ | ✅ |", row(DOMAIN))
            self.assertIn("| ARM64 | ✅ | ✅ | ✅ |  |", row(ROOTS))
            self.assertIn("| ARM64 | ✅ | ✅ | ✅ |  |", row(REVERSAL))
            (results / "results-windows-arm64.txt").unlink()
            self.assertIn("| ARM64 | ✅ |  | ✅ |  |", row(DOMAIN))


if __name__ == "__main__":
    unittest.main()
