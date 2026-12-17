#!/usr/bin/env python3
"""Check that the KZG blob commitment proof has the expected profile coverage."""

import json
from pathlib import Path
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parent))
from hmac_equal import KZG_BLOB_TO_KZG_COMMITMENT, expected_statement
from hmac_equal import MODULAR_PROOFS, validate_kzg_blob_to_kzg_commitment_requirements

ROOT = Path(__file__).resolve().parents[2]
LEAF = "crypto_kzg_blob_to_kzg_commitment"


class KzgBlobToKzgCommitmentRegistrationTests(unittest.TestCase):
    def test_ci_runs_the_registered_proof(self):
        ci = (ROOT / ".github/workflows/ci.yml").read_text()
        job = ci.split("  kzg-blob-to-kzg-commitment-proofs:\n", 1)[1].split("\n  kzg-compute-cells-proofs:", 1)[0]
        self.assertIn("tests/runner/check_kzg_blob_to_kzg_commitment_supporting_proofs.sh", job)
        results_needs = next(line for line in ci.splitlines() if line.startswith("    needs: [supporting-proofs,"))
        self.assertEqual(results_needs.count("kzg-blob-to-kzg-commitment-proofs"), 1)
        self.assertIn("hmac_equal.py check --kzg-blob-to-kzg-commitment", job)
        self.assertIn("vars.KZG_BLOB_TO_KZG_COMMITMENT_EXPECTED_MANIFEST_B64", job)
        self.assertIn("vars.KZG_BLOB_TO_KZG_COMMITMENT_EXPECTED_MANIFEST_SHA256", job)
        self.assertNotIn("if: vars.KZG_BLOB_TO_KZG_COMMITMENT_EXPECTED_MANIFEST", job)
        pins = (ROOT / ".github/workflows/arm64-equal-pin.yml").read_text()
        self.assertNotIn("if: vars.KZG_BLOB_TO_KZG_COMMITMENT_EXPECTED_MANIFEST", pins)
        self.assertIn("hmac_equal.py verify --kzg-blob-to-kzg-commitment", pins)
        self.assertIn("name: kzg-blob-to-kzg-commitment-equal-checked", pins)

    def test_claim_matches_scope(self):
        scope = json.loads((ROOT / "lean/verification-scope.json").read_text())["kzg_blob_to_kzg_commitment_equal"]
        self.assertEqual(KZG_BLOB_TO_KZG_COMMITMENT.claims, {
            target: {"profile": entry["abi"], "theorems": entry["theorems"]}
            for target, entry in scope["targets"].items()
        })
        self.assertEqual(len(KZG_BLOB_TO_KZG_COMMITMENT.claims), 13)
        for target in scope["targets"].values():
            self.assertEqual(target["entries"], [LEAF])
            self.assertTrue(all((ROOT / path).is_file() for path in target["statement_modules"].values()))
        statement = expected_statement(KZG_BLOB_TO_KZG_COMMITMENT)
        self.assertEqual(statement.count("kzg_blob_to_kzg_commitment.equal"), 4)
        self.assertIn("match blobToKzgCommitment st blob with", statement)
        self.assertIn("SailWrapper env.schedule es.length", statement)
        self.assertEqual(len(KZG_BLOB_TO_KZG_COMMITMENT.targets), 7)
        self.assertEqual(KZG_BLOB_TO_KZG_COMMITMENT.functions, (LEAF,))
        self.assertIs(MODULAR_PROOFS["kzg-blob-to-kzg-commitment"], KZG_BLOB_TO_KZG_COMMITMENT)
        validate_kzg_blob_to_kzg_commitment_requirements(ROOT, KZG_BLOB_TO_KZG_COMMITMENT)
        for claim in KZG_BLOB_TO_KZG_COMMITMENT.theorems:
            self.assertTrue(claim.endswith(".kzg_blob_to_kzg_commitment.equal"))
        self.assertEqual(len(KZG_BLOB_TO_KZG_COMMITMENT.theorems), 3)


if __name__ == "__main__":
    unittest.main()
