#!/usr/bin/env python3
"""Check that the KZG compute cells proof has the expected profile coverage."""

import json
from pathlib import Path
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parent))
from hmac_equal import KZG_COMPUTE_CELLS, expected_statement
from hmac_equal import MODULAR_PROOFS, validate_kzg_compute_cells_requirements

ROOT = Path(__file__).resolve().parents[2]
LEAF = "crypto_kzg_compute_cells"


class KzgComputeCellsRegistrationTests(unittest.TestCase):
    def test_ci_runs_the_registered_proof(self):
        ci = (ROOT / ".github/workflows/ci.yml").read_text()
        job = ci.split("  kzg-compute-cells-proofs:\n", 1)[1].split("\n  kzg-extended-cells-proofs:", 1)[0]
        self.assertIn("tests/runner/check_kzg_compute_cells_supporting_proofs.sh", job)
        results_needs = next(line for line in ci.splitlines() if line.startswith("    needs: [supporting-proofs,"))
        self.assertEqual(results_needs.count("kzg-compute-cells-proofs"), 1)
        self.assertIn("hmac_equal.py check --kzg-compute-cells", job)
        self.assertIn("vars.KZG_COMPUTE_CELLS_EXPECTED_MANIFEST_B64", job)
        self.assertIn("vars.KZG_COMPUTE_CELLS_EXPECTED_MANIFEST_SHA256", job)
        self.assertNotIn("if: vars.KZG_COMPUTE_CELLS_EXPECTED_MANIFEST", job)
        pins = (ROOT / ".github/workflows/arm64-equal-pin.yml").read_text()
        self.assertNotIn("if: vars.KZG_COMPUTE_CELLS_EXPECTED_MANIFEST", pins)
        self.assertIn("hmac_equal.py verify --kzg-compute-cells", pins)
        self.assertIn("name: kzg-compute-cells-equal-checked", pins)

    def test_claim_matches_scope(self):
        scope = json.loads((ROOT / "lean/verification-scope.json").read_text())["kzg_compute_cells_equal"]
        self.assertEqual(KZG_COMPUTE_CELLS.claims, {
            target: {"profile": entry["abi"], "theorems": entry["theorems"]}
            for target, entry in scope["targets"].items()
        })
        self.assertEqual(len(KZG_COMPUTE_CELLS.claims), 13)
        for target in scope["targets"].values():
            self.assertEqual(target["entries"], [LEAF])
            self.assertTrue(all((ROOT / path).is_file() for path in target["statement_modules"].values()))
        statement = expected_statement(KZG_COMPUTE_CELLS)
        self.assertEqual(statement.count("kzg_compute_cells.equal"), 4)
        self.assertIn("match computeCells blob with", statement)
        self.assertIn("SailWrapper env.schedule es.length", statement)
        self.assertEqual(len(KZG_COMPUTE_CELLS.targets), 7)
        self.assertEqual(KZG_COMPUTE_CELLS.functions, (LEAF,))
        self.assertIs(MODULAR_PROOFS["kzg-compute-cells"], KZG_COMPUTE_CELLS)
        validate_kzg_compute_cells_requirements(ROOT, KZG_COMPUTE_CELLS)
        for claim in KZG_COMPUTE_CELLS.theorems:
            self.assertTrue(claim.endswith(".kzg_compute_cells.equal"))
        self.assertEqual(len(KZG_COMPUTE_CELLS.theorems), 3)


if __name__ == "__main__":
    unittest.main()
