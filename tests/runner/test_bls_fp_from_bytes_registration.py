#!/usr/bin/env python3
"""Check canonical parser proof and accelerated-image receipt binding."""
import json
from pathlib import Path
import sys
import unittest
from unittest.mock import patch

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "tests/runner"))
from hmac_equal import BLS_FP_FROM_BYTES, check_bls_fp_from_bytes_artifacts, expected_statement

class ParserRegistrationTests(unittest.TestCase):
    def test_scope_and_statement_include_all_implementations(self):
        scope = json.loads((ROOT / "lean/verification-scope.json").read_text())["bls_fp_from_bytes_equal"]
        self.assertEqual({k: v for k, v in BLS_FP_FROM_BYTES.claims.items() if not k.endswith("-sha")}, {
            target: {"profile": entry["abi"], "theorems": entry["theorems"]}
            for target, entry in scope["targets"].items()})
        self.assertEqual(len(BLS_FP_FROM_BYTES.claims), 13)
        for target, (isa, profile) in BLS_FP_FROM_BYTES.targets.items():
            if isa != "RISCV64":
                claim = BLS_FP_FROM_BYTES.claims[target + "-sha"]
                self.assertEqual(claim["profile"], profile + " accelerated")
                theorem = claim["theorems"]["crypto_bls_fp_from_bytes"]
                if isa == "X86_64":
                    self.assertEqual(theorem, scope["accelerated_x86_theorem"])
                else:
                    self.assertEqual(theorem, BLS_FP_FROM_BYTES.claims[target]["theorems"]["crypto_bls_fp_from_bytes"])
        self.assertEqual(len(BLS_FP_FROM_BYTES.theorems), 4)
        self.assertIn(scope["accelerated_x86_theorem"], BLS_FP_FROM_BYTES.theorems)
        self.assertIn(scope["accelerated_x86_theorem"], expected_statement(BLS_FP_FROM_BYTES))

    def test_missing_accelerated_profile_fails(self):
        targets = set(BLS_FP_FROM_BYTES.targets)
        baseline = {target: {} for target in targets}
        accelerated = {target: {} for target in targets - {"linux-riscv64"}}
        with patch("check_bls_fp_from_bytes_standard_images.check", side_effect=[baseline, accelerated]):
            result = check_bls_fp_from_bytes_artifacts(ROOT / "build", "llvm-nm", ROOT)
        self.assertEqual(set(result), targets | {target + "-sha" for target in accelerated})
        for missing in accelerated:
            incomplete = {target: value for target, value in accelerated.items() if target != missing}
            with patch("check_bls_fp_from_bytes_standard_images.check", side_effect=[baseline, incomplete]):
                with self.assertRaisesRegex(ValueError, "six accelerated"):
                    check_bls_fp_from_bytes_artifacts(ROOT / "build", "llvm-nm", ROOT)

if __name__ == "__main__":
    unittest.main()
