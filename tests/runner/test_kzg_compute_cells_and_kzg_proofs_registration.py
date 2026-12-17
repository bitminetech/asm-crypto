#!/usr/bin/env python3
"""Check that the KZG compute cells and KZG proofs proof has the expected profile coverage."""

import json
from pathlib import Path
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parent))
from hmac_equal import KZG_COMPUTE_CELLS_AND_KZG_PROOFS, expected_statement, source_digest
from hmac_equal import MODULAR_PROOFS, validate_kzg_compute_cells_and_kzg_proofs_requirements

ROOT = Path(__file__).resolve().parents[2]
LEAF = "crypto_kzg_compute_cells_and_kzg_proofs"


class KzgComputeCellsAndKzgProofsRegistrationTests(unittest.TestCase):
    def test_ci_runs_the_registered_proof(self):
        ci = (ROOT / ".github/workflows/ci.yml").read_text()
        job = ci.split("  kzg-compute-cells-and-kzg-proofs-proofs:\n", 1)[1].split("\n  kzg-compute-cells-proofs:", 1)[0]
        self.assertIn("tests/runner/check_kzg_compute_cells_and_kzg_proofs_supporting_proofs.sh", job)
        results_needs = next(line for line in ci.splitlines() if line.startswith("    needs: [supporting-proofs,"))
        self.assertEqual(results_needs.count("kzg-compute-cells-and-kzg-proofs-proofs"), 1)
        self.assertIn("hmac_equal.py check --kzg-compute-cells-and-kzg-proofs", job)
        self.assertIn("vars.KZG_COMPUTE_CELLS_AND_KZG_PROOFS_EXPECTED_MANIFEST_B64", job)
        self.assertIn("vars.KZG_COMPUTE_CELLS_AND_KZG_PROOFS_EXPECTED_MANIFEST_SHA256", job)
        self.assertNotIn("if: vars.KZG_COMPUTE_CELLS_AND_KZG_PROOFS_EXPECTED_MANIFEST", job)
        pins = (ROOT / ".github/workflows/arm64-equal-pin.yml").read_text()
        self.assertNotIn("if: vars.KZG_COMPUTE_CELLS_AND_KZG_PROOFS_EXPECTED_MANIFEST", pins)
        self.assertIn("hmac_equal.py verify --kzg-compute-cells-and-kzg-proofs", pins)
        self.assertIn("name: kzg-compute-cells-and-kzg-proofs-equal-checked", pins)

    def test_documentation_pin(self):
        proof = KZG_COMPUTE_CELLS_AND_KZG_PROOFS
        digest = source_digest(ROOT, ROOT / proof.documentation, proof)
        self.assertRegex(digest, r"^[0-9a-f]{64}$")

    def test_claim_matches_scope(self):
        scope = json.loads((ROOT / "lean/verification-scope.json").read_text())["kzg_compute_cells_and_kzg_proofs_equal"]
        self.assertEqual(KZG_COMPUTE_CELLS_AND_KZG_PROOFS.claims, {
            target: {"profile": entry["abi"], "theorems": entry["theorems"]}
            for target, entry in scope["targets"].items()
        })
        self.assertEqual(len(KZG_COMPUTE_CELLS_AND_KZG_PROOFS.claims), 13)
        for target in scope["targets"].values():
            self.assertEqual(target["entries"], [LEAF])
            self.assertTrue(all((ROOT / path).is_file() for path in target["statement_modules"].values()))
        statement = expected_statement(KZG_COMPUTE_CELLS_AND_KZG_PROOFS)
        self.assertEqual(statement.count("kzg_compute_cells_and_kzg_proofs.equal"), 4)
        self.assertIn("match computeCellsAndKzgProofs st blob with", statement)
        self.assertIn("SailWrapper env.schedule es.length", statement)
        self.assertEqual(len(KZG_COMPUTE_CELLS_AND_KZG_PROOFS.targets), 7)
        self.assertEqual(KZG_COMPUTE_CELLS_AND_KZG_PROOFS.functions, (LEAF,))
        self.assertIs(MODULAR_PROOFS["kzg-compute-cells-and-kzg-proofs"], KZG_COMPUTE_CELLS_AND_KZG_PROOFS)
        validate_kzg_compute_cells_and_kzg_proofs_requirements(ROOT, KZG_COMPUTE_CELLS_AND_KZG_PROOFS)
        for claim in KZG_COMPUTE_CELLS_AND_KZG_PROOFS.theorems:
            self.assertTrue(claim.endswith(".kzg_compute_cells_and_kzg_proofs.equal"))
        self.assertEqual(len(KZG_COMPUTE_CELLS_AND_KZG_PROOFS.theorems), 3)


if __name__ == "__main__":
    unittest.main()
