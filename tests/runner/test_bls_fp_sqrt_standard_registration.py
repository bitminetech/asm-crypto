import json
import unittest
from pathlib import Path
from unittest.mock import patch

from hmac_equal import BLS_FP_SQRT, check_bls_fp_sqrt_artifacts, expected_statement

ROOT = Path(__file__).resolve().parents[2]

class BlsFpSqrtRegistrationTests(unittest.TestCase):
    def test_all_profiles_name_exact_checked_roots(self):
        scope = json.loads((ROOT / "lean/verification-scope.json").read_text())["bls_fp_sqrt_equal"]
        self.assertEqual(set(scope["targets"]), set(BLS_FP_SQRT.claims))
        self.assertEqual(len(BLS_FP_SQRT.claims), 13)
        statement = expected_statement(BLS_FP_SQRT)
        for target, claim in BLS_FP_SQRT.claims.items():
            self.assertEqual(scope["targets"][target]["theorems"], claim["theorems"])
            self.assertIn(claim["theorems"]["crypto_bls_fp_sqrt"], statement)
            self.assertTrue((ROOT / scope["targets"][target]["statement_modules"]["crypto_bls_fp_sqrt"]).is_file())
        self.assertIn("EthLib.Cryptography.Bls.Fp.sqrt", statement)
        self.assertIn("failure_iff_not_square", statement)
        self.assertIn("observedAccessEvent e).writes p", statement)
        self.assertIn("memoryEvent a).writes p", statement)
        self.assertIn("ReportedAccess e.1 e.2.1 e.2.2).writes p", statement)

    def test_missing_or_extra_profile_fails_closed(self):
        complete = {target: {} for target in BLS_FP_SQRT.claims}
        with patch("check_bls_fp_sqrt_standard_linked_images.check", return_value=complete):
            self.assertEqual(check_bls_fp_sqrt_artifacts(None, None, None), complete)
        for target in complete:
            with self.subTest(target=target), patch("check_bls_fp_sqrt_standard_linked_images.check", return_value={k:v for k,v in complete.items() if k != target}):
                with self.assertRaises(ValueError): check_bls_fp_sqrt_artifacts(None, None, None)
        with patch("check_bls_fp_sqrt_standard_linked_images.check", return_value=complete | {"linux-riscv64-sha": {}}):
            with self.assertRaises(ValueError): check_bls_fp_sqrt_artifacts(None, None, None)

if __name__ == "__main__": unittest.main()
