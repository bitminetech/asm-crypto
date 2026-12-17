#!/usr/bin/env python3
"""Check that the KZG G1 FFT proof has the expected profile coverage."""

import json
from pathlib import Path
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parent))
from hmac_equal import KZG_G1_FFT, expected_statement
from hmac_equal import MODULAR_PROOFS, validate_kzg_g1_fft_requirements

ROOT = Path(__file__).resolve().parents[2]
LEAF = "crypto_kzg_g1_fft"


class KzgG1FftRegistrationTests(unittest.TestCase):
    def test_ci_runs_the_registered_proof(self):
        ci = (ROOT / ".github/workflows/ci.yml").read_text()
        job = ci.split("  kzg-g1-fft-proofs:\n", 1)[1].split("\n  kzg-fft-proofs:", 1)[0]
        self.assertIn("tests/runner/check_kzg_g1_fft_supporting_proofs.sh", job)
        results_needs = next(line for line in ci.splitlines() if line.startswith("    needs: [supporting-proofs,"))
        self.assertEqual(results_needs.count("kzg-g1-fft-proofs"), 1)
        self.assertIn("hmac_equal.py check --kzg-g1-fft", job)
        self.assertIn("vars.KZG_G1_FFT_EXPECTED_MANIFEST_B64", job)
        self.assertIn("vars.KZG_G1_FFT_EXPECTED_MANIFEST_SHA256", job)
        self.assertNotIn("if: vars.KZG_G1_FFT_EXPECTED_MANIFEST", job)
        pins = (ROOT / ".github/workflows/arm64-equal-pin.yml").read_text()
        self.assertNotIn("if: vars.KZG_G1_FFT_EXPECTED_MANIFEST", pins)
        self.assertIn("hmac_equal.py verify --kzg-g1-fft", pins)
        self.assertIn("name: kzg-g1-fft-equal-checked", pins)

    def test_claim_matches_scope(self):
        scope = json.loads((ROOT / "lean/verification-scope.json").read_text())["kzg_g1_fft_equal"]
        self.assertEqual(KZG_G1_FFT.claims, {
            target: {"profile": entry["abi"], "theorems": entry["theorems"]}
            for target, entry in scope["targets"].items()
        })
        self.assertEqual(len(KZG_G1_FFT.claims), 13)
        for target in scope["targets"].values():
            self.assertEqual(target["entries"], [LEAF])
            self.assertTrue(all((ROOT / path).is_file() for path in target["statement_modules"].values()))
        statement = expected_statement(KZG_G1_FFT)
        self.assertEqual(statement.count("kzg_g1_fft.equal"), 3)
        self.assertIn("fftG1 (asVector r.k (cells r.state m)).toArray", statement)
        self.assertIn("SailRun c.cpu env.schedule", statement)
        self.assertEqual(len(KZG_G1_FFT.targets), 7)
        self.assertEqual(KZG_G1_FFT.functions, (LEAF,))
        self.assertIs(MODULAR_PROOFS["kzg-g1-fft"], KZG_G1_FFT)
        validate_kzg_g1_fft_requirements(ROOT, KZG_G1_FFT)
        for claim in KZG_G1_FFT.theorems:
            self.assertTrue(claim.endswith(".kzg_g1_fft.equal"))
        self.assertEqual(len(KZG_G1_FFT.theorems), 3)


if __name__ == "__main__":
    unittest.main()
