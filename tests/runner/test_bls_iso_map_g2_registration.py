#!/usr/bin/env python3
"""Check that the BLS bls-iso-map-g2 proof has the expected profile coverage."""

import json
from pathlib import Path
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parent))
from hmac_equal import BLS_ISO_MAP_G2, expected_statement
from hmac_equal import MODULAR_PROOFS, validate_bls_iso_map_g2_requirements

ROOT = Path(__file__).resolve().parents[2]
LEAF = "crypto_bls_iso_map_g2"


class BlsIsoMapG2RegistrationTests(unittest.TestCase):
    def test_ci_runs_the_registered_proof(self):
        ci = (ROOT / ".github/workflows/ci.yml").read_text()
        job = ci.split("  bls-iso-map-g2-proofs:\n", 1)[1].split("\n  bls-swu-g-proofs:", 1)[0]
        self.assertIn("tests/runner/check_bls_iso_map_g2_supporting_proofs.sh", job)
        results_needs = next(line for line in ci.splitlines() if line.startswith("    needs: [supporting-proofs,"))
        self.assertEqual(results_needs.count("bls-iso-map-g2-proofs"), 1)
        self.assertIn("hmac_equal.py check --bls-iso-map-g2", job)
        self.assertIn("vars.BLS_ISO_MAP_G2_EXPECTED_MANIFEST_B64", job)
        self.assertIn("vars.BLS_ISO_MAP_G2_EXPECTED_MANIFEST_SHA256", job)
        self.assertNotIn("if: vars.BLS_ISO_MAP_G2_EXPECTED_MANIFEST", job)
        pins = (ROOT / ".github/workflows/arm64-equal-pin.yml").read_text()
        self.assertNotIn("if: vars.BLS_ISO_MAP_G2_EXPECTED_MANIFEST", pins)
        self.assertIn("hmac_equal.py verify --bls-iso-map-g2", pins)
        self.assertIn("name: bls-iso-map-g2-equal-checked", pins)

    def test_claim_matches_scope(self):
        scope = json.loads((ROOT / "lean/verification-scope.json").read_text())["bls_iso_map_g2_equal"]
        self.assertEqual(BLS_ISO_MAP_G2.claims, {
            target: {"profile": entry["abi"], "theorems": entry["theorems"]}
            for target, entry in scope["targets"].items()
        })
        self.assertEqual(len(BLS_ISO_MAP_G2.claims), 13)
        for target in scope["targets"].values():
            self.assertEqual(target["entries"], [LEAF])
            self.assertTrue(all((ROOT / path).is_file() for path in target["statement_modules"].values()))
        statement = expected_statement(BLS_ISO_MAP_G2)
        self.assertEqual(statement.count("bls_iso_map_g2.equal"), 4)
        self.assertIn("isoMapG2 x y", statement)
        self.assertIn("SailPath env.schedule", statement)
        self.assertEqual(len(BLS_ISO_MAP_G2.targets), 7)
        self.assertEqual(BLS_ISO_MAP_G2.functions, (LEAF,))
        self.assertIs(MODULAR_PROOFS["bls-iso-map-g2"], BLS_ISO_MAP_G2)
        validate_bls_iso_map_g2_requirements(ROOT, BLS_ISO_MAP_G2)
        for claim in BLS_ISO_MAP_G2.theorems:
            self.assertTrue(claim.endswith(".bls_iso_map_g2.equal"))
        self.assertEqual(len(BLS_ISO_MAP_G2.theorems), 4)


if __name__ == "__main__":
    unittest.main()
