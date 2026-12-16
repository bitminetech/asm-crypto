#!/usr/bin/env python3
"""Check that the KZG extended cells proof has the expected profile coverage."""

import json
from pathlib import Path
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parent))
from hmac_equal import KZG_EXTENDED_CELLS, expected_statement
from hmac_equal import MODULAR_PROOFS, validate_kzg_extended_cells_requirements

ROOT = Path(__file__).resolve().parents[2]
LEAF = "crypto_kzg_extended_cells"


class KzgExtendedCellsRegistrationTests(unittest.TestCase):
    def test_ci_runs_the_registered_proof(self):
        ci = (ROOT / ".github/workflows/ci.yml").read_text()
        job = ci.split("  kzg-extended-cells-proofs:\n", 1)[1].split("\n  kzg-coset-fft-proofs:", 1)[0]
        self.assertIn("tests/runner/check_kzg_extended_cells_supporting_proofs.sh", job)
        results_needs = next(line for line in ci.splitlines() if line.startswith("    needs: [supporting-proofs,"))
        self.assertEqual(results_needs.count("kzg-extended-cells-proofs"), 1)
        self.assertIn("hmac_equal.py check --kzg-extended-cells", job)
        self.assertIn("vars.KZG_EXTENDED_CELLS_EXPECTED_MANIFEST_B64", job)
        self.assertIn("vars.KZG_EXTENDED_CELLS_EXPECTED_MANIFEST_SHA256", job)
        self.assertNotIn("if: vars.KZG_EXTENDED_CELLS_EXPECTED_MANIFEST", job)
        pins = (ROOT / ".github/workflows/arm64-equal-pin.yml").read_text()
        self.assertNotIn("if: vars.KZG_EXTENDED_CELLS_EXPECTED_MANIFEST", pins)
        self.assertIn("hmac_equal.py verify --kzg-extended-cells", pins)
        self.assertIn("name: kzg-extended-cells-equal-checked", pins)

    def test_claim_matches_scope(self):
        scope = json.loads((ROOT / "lean/verification-scope.json").read_text())["kzg_extended_cells_equal"]
        self.assertEqual(KZG_EXTENDED_CELLS.claims, {
            target: {"profile": entry["abi"], "theorems": entry["theorems"]}
            for target, entry in scope["targets"].items()
        })
        self.assertEqual(len(KZG_EXTENDED_CELLS.claims), 13)
        for target in scope["targets"].values():
            self.assertEqual(target["entries"], [LEAF])
            self.assertTrue(all((ROOT / path).is_file() for path in target["statement_modules"].values()))
        statement = expected_statement(KZG_EXTENDED_CELLS)
        self.assertEqual(statement.count("kzg_extended_cells.equal"), 4)
        self.assertIn("cellsOfExtendedEvaluations (extendedEvaluations (input.map decodeValue).toArray)", statement)
        self.assertIn("SailExecution c env es out", statement)
        self.assertEqual(len(KZG_EXTENDED_CELLS.targets), 7)
        self.assertEqual(KZG_EXTENDED_CELLS.functions, (LEAF,))
        self.assertIs(MODULAR_PROOFS["kzg-extended-cells"], KZG_EXTENDED_CELLS)
        validate_kzg_extended_cells_requirements(ROOT, KZG_EXTENDED_CELLS)
        for claim in KZG_EXTENDED_CELLS.theorems:
            self.assertTrue(claim.endswith(".kzg_extended_cells.equal"))
        self.assertEqual(len(KZG_EXTENDED_CELLS.theorems), 3)


if __name__ == "__main__":
    unittest.main()
