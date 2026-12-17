#!/usr/bin/env python3
"""Check that the KZG blob proof has the expected profile coverage."""

import json
from pathlib import Path
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parent))
from hmac_equal import KZG_COMPUTE_BLOB_KZG_PROOF, expected_statement
from hmac_equal import MODULAR_PROOFS, validate_kzg_compute_blob_kzg_proof_requirements

ROOT = Path(__file__).resolve().parents[2]
LEAF = "crypto_kzg_compute_blob_kzg_proof"


class KzgComputeBlobKzgProofRegistrationTests(unittest.TestCase):
    def test_ci_runs_the_registered_proof(self):
        ci = (ROOT / ".github/workflows/ci.yml").read_text()
        job = ci.split("  kzg-compute-blob-kzg-proof-proofs:\n", 1)[1].split("\n  kzg-compute-kzg-proof-proofs:", 1)[0]
        self.assertIn("tests/runner/check_kzg_compute_blob_kzg_proof_supporting_proofs.sh", job)
        results_needs = next(line for line in ci.splitlines() if line.startswith("    needs: [supporting-proofs,"))
        self.assertEqual(results_needs.count("kzg-compute-blob-kzg-proof-proofs"), 1)
        self.assertIn("hmac_equal.py check --kzg-compute-blob-kzg-proof", job)
        self.assertIn("vars.KZG_COMPUTE_BLOB_KZG_PROOF_EXPECTED_MANIFEST_B64", job)
        self.assertIn("vars.KZG_COMPUTE_BLOB_KZG_PROOF_EXPECTED_MANIFEST_SHA256", job)
        self.assertNotIn("if: vars.KZG_COMPUTE_BLOB_KZG_PROOF_EXPECTED_MANIFEST", job)
        pins = (ROOT / ".github/workflows/arm64-equal-pin.yml").read_text()
        self.assertNotIn("if: vars.KZG_COMPUTE_BLOB_KZG_PROOF_EXPECTED_MANIFEST", pins)
        self.assertIn("hmac_equal.py verify --kzg-compute-blob-kzg-proof", pins)
        self.assertIn("name: kzg-compute-blob-kzg-proof-equal-checked", pins)

    def test_claim_matches_scope(self):
        scope = json.loads((ROOT / "lean/verification-scope.json").read_text())["kzg_compute_blob_kzg_proof_equal"]
        self.assertEqual(KZG_COMPUTE_BLOB_KZG_PROOF.claims, {
            target: {"profile": entry["abi"], "theorems": entry["theorems"]}
            for target, entry in scope["targets"].items()
        })
        self.assertEqual(len(KZG_COMPUTE_BLOB_KZG_PROOF.claims), 13)
        for target in scope["targets"].values():
            self.assertEqual(target["entries"], [LEAF])
            self.assertTrue(all((ROOT / path).is_file() for path in target["statement_modules"].values()))
        statement = expected_statement(KZG_COMPUTE_BLOB_KZG_PROOF)
        self.assertEqual(statement.count("kzg_compute_blob_kzg_proof.equal"), 3)
        self.assertIn("match computeBlobKzgProof st blob z with", statement)
        self.assertIn("SailWrapper env.schedule es.length", statement)
        self.assertEqual(len(KZG_COMPUTE_BLOB_KZG_PROOF.targets), 7)
        self.assertEqual(KZG_COMPUTE_BLOB_KZG_PROOF.functions, (LEAF,))
        self.assertIs(MODULAR_PROOFS["kzg-compute-blob-kzg-proof"], KZG_COMPUTE_BLOB_KZG_PROOF)
        validate_kzg_compute_blob_kzg_proof_requirements(ROOT, KZG_COMPUTE_BLOB_KZG_PROOF)
        for claim in KZG_COMPUTE_BLOB_KZG_PROOF.theorems:
            self.assertTrue(claim.endswith(".kzg_compute_blob_kzg_proof.equal"))
        self.assertEqual(len(KZG_COMPUTE_BLOB_KZG_PROOF.theorems), 3)


if __name__ == "__main__":
    unittest.main()
