import json
import sys
import unittest
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))

from hmac_equal import BLS_G2_MUL, expected_statement
from proof_replay_evidence import RECIPES


ROOT = Path(__file__).resolve().parents[2]


class BlsG2MulRegistrationTests(unittest.TestCase):
    def test_producer_and_trusted_verifier_select_the_same_proof(self):
        producer = (ROOT / ".github/workflows/ci.yml").read_text()
        job = producer.split("  bls-g2-mul-proofs:\n", 1)[1].split("\n  bls-g2-add-proofs:\n", 1)[0]
        dependencies = [line for line in producer.splitlines() if "needs: [supporting-proofs," in line]
        self.assertEqual(len(dependencies), 1)
        self.assertEqual(dependencies[0].count("bls-g2-mul-proofs"), 1)
        self.assertIn("proofs: --bls-g2-mul", job)
        self.assertIn("hmac_equal.py check --bls-g2-mul", job)
        self.assertIn("BLS_G2_MUL_EXPECTED_MANIFEST_SHA256", job)
        receipts = producer.split('if [ "$BLS_G2_MUL_PROOFS_RESULT"', 1)[1].split(
            '          if [ "$BLS_G2_ADD_PROOFS_RESULT"', 1
        )[0]
        self.assertIn("--modular-equal-receipt bls-g2-mul", receipts)
        self.assertNotIn("--bls-g1-add-affine-equal-receipt", receipts)
        trusted = (ROOT / ".github/workflows/arm64-equal-pin.yml").read_text()
        self.assertIn("hmac_equal.py verify --bls-g2-mul", trusted)
        self.assertIn("name: bls-g2-mul-equal-checked", trusted)

    def test_only_g2_multiplication_is_in_scope(self):
        statement = expected_statement(BLS_G2_MUL)
        self.assertEqual(statement.count(".bls_g2_mul.equal"), 4)
        self.assertEqual(len(BLS_G2_MUL.claims), 13)
        self.assertEqual(len(BLS_G2_MUL.targets), 7)
        self.assertEqual(BLS_G2_MUL.functions, ("crypto_bls_g2_mul",))
        self.assertEqual(RECIPES["bls-g2-mul"][0], "Proofs.BlsG2MulEqual")
        self.assertIn("crypto_bls_g2_mul", BLS_G2_MUL.result_functions)

    def test_scope_binds_each_supported_profile(self):
        scope = json.loads((ROOT / "lean/verification-scope.json").read_text())["bls_g2_mul_equal"]
        self.assertEqual(BLS_G2_MUL.claims, {
            target: {"profile": detail["abi"], "theorems": detail["theorems"]}
            for target, detail in scope["targets"].items()
        })
        self.assertEqual(RECIPES["bls-g2-mul"][1], scope["expected_statement"])
        self.assertEqual(scope["targets"]["linux-riscv64"]["compressed_return_fetch_suffix_hex"], "0100")
        self.assertEqual(scope["targets"]["linux-x86_64-sha"]["step_bound"], 11051258)
        for detail in scope["targets"].values():
            self.assertEqual(detail["entries"], ["crypto_bls_g2_mul"])
            self.assertTrue(all((ROOT / path).is_file() for path in detail["statement_modules"].values()))


if __name__ == "__main__":
    unittest.main()
