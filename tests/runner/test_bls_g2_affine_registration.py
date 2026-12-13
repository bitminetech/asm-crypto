"""Check the G2 affine scope and the independent replay entry points."""
import json
from pathlib import Path
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parent))
from hmac_equal import BLS_G2_AFFINE, expected_statement

ROOT = Path(__file__).resolve().parents[2]


class BlsG2AffineRegistrationTests(unittest.TestCase):
    def test_linked_profiles_and_expected_statements(self):
        scope = json.loads((ROOT / "lean/verification-scope.json").read_text())["bls_g2_affine_equal"]
        claims = {key: {"profile": value["abi"], "theorems": value["theorems"]}
                  for key, value in scope["targets"].items()}
        self.assertEqual(claims, BLS_G2_AFFINE.claims)
        self.assertEqual(len(claims), 13)
        self.assertEqual(scope["expected_manifest_variable"], "BLS_G2_AFFINE_EXPECTED_MANIFEST_B64")
        self.assertEqual(scope["expected_manifest_sha256_variable"], "BLS_G2_AFFINE_EXPECTED_MANIFEST_SHA256")
        self.assertEqual(scope["targets"]["linux-riscv64"]["compressed_return_fetch_suffix_hex"], "0000")
        self.assertEqual(BLS_G2_AFFINE.functions, ("crypto_bls_g2_affine",))
        selected = (ROOT / scope["expected_statement"]).read_text()
        self.assertEqual(selected, expected_statement(BLS_G2_AFFINE))
        self.assertEqual(selected.count("bls_g2_affine.equal"), 4)
        self.assertEqual(scope["reference"]["upstream_entry"], "EthLib.Cryptography.Bls.G1.toAffine")
        self.assertEqual(scope["reference"]["specialization"], "G2 = G1 (Fp2 F)")
        self.assertEqual(scope["reference"]["ethlib_commit"], "784bccaf1632af158cbe8fd7c056137cfd6c47b8")

    def test_protected_and_independent_paths_require_fresh_replay(self):
        protected = (ROOT / ".github/workflows/ci.yml").read_text()
        job = protected.split("  bls-g2-affine-proofs:\n", 1)[1].split("  bls-psi2-proofs:\n", 1)[0]
        self.assertIn("check_bls_g2_affine_supporting_proofs.sh", job)
        self.assertIn("hmac_equal.py check --bls-g2-affine", job)
        self.assertNotIn("select-lean-replay", job)
        trusted = (ROOT / ".github/workflows/arm64-equal-pin.yml").read_text()
        self.assertIn("trusted/tests/runner/hmac_equal.py verify --bls-g2-affine", trusted)
        self.assertIn("name: bls-g2-affine-equal-checked", trusted)


if __name__ == "__main__":
    unittest.main()
