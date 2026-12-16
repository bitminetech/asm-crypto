import json
import sys
import unittest
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))

from hmac_equal import BLS_CLEAR_COFACTOR, expected_statement
from proof_replay_evidence import RECIPES


ROOT = Path(__file__).resolve().parents[2]


class BlsClearCofactorRegistrationTests(unittest.TestCase):
    def test_producer_and_trusted_verifier_select_the_same_proof(self):
        producer = (ROOT / ".github/workflows/ci.yml").read_text()
        job = producer.split("  bls-clear-cofactor-proofs:\n", 1)[1].split("\n  bls-g2-mul-neg-x-proofs:\n", 1)[0]
        dependencies = [line for line in producer.splitlines() if "needs: [supporting-proofs," in line]
        self.assertEqual(len(dependencies), 1)
        self.assertEqual(dependencies[0].count("bls-clear-cofactor-proofs"), 1)
        self.assertIn("proofs: --bls-clear-cofactor", job)
        self.assertIn("hmac_equal.py check --bls-clear-cofactor", job)
        self.assertIn("BLS_CLEAR_COFACTOR_EXPECTED_MANIFEST_SHA256", job)
        receipts = producer.split('if [ "$BLS_CLEAR_COFACTOR_PROOFS_RESULT"', 1)[1].split(
            '          if [ "$BLS_G2_MUL_NEG_X_PROOFS_RESULT"', 1
        )[0]
        self.assertIn("--modular-equal-receipt bls-clear-cofactor", receipts)
        self.assertNotIn("--bls-g1-add-affine-equal-receipt", receipts)
        trusted = (ROOT / ".github/workflows/arm64-equal-pin.yml").read_text()
        self.assertIn("hmac_equal.py verify --bls-clear-cofactor", trusted)
        self.assertIn("name: bls-clear-cofactor-equal-checked", trusted)

    def test_only_clear_cofactor_is_in_scope(self):
        statement = expected_statement(BLS_CLEAR_COFACTOR)
        self.assertEqual(statement.count(".bls_clear_cofactor.equal"), 4)
        self.assertEqual(len(BLS_CLEAR_COFACTOR.claims), 13)
        self.assertEqual(len(BLS_CLEAR_COFACTOR.targets), 7)
        self.assertEqual(BLS_CLEAR_COFACTOR.functions, ("crypto_bls_clear_cofactor",))
        self.assertEqual(RECIPES["bls-clear-cofactor"][0], "Proofs.BlsClearCofactorEqual")
        self.assertIn("crypto_bls_clear_cofactor", BLS_CLEAR_COFACTOR.result_functions)

    def test_scope_binds_each_supported_profile(self):
        scope = json.loads((ROOT / "lean/verification-scope.json").read_text())["bls_clear_cofactor_equal"]
        self.assertEqual(BLS_CLEAR_COFACTOR.claims, {
            target: {"profile": detail["abi"], "theorems": detail["theorems"]}
            for target, detail in scope["targets"].items()
        })
        self.assertEqual(RECIPES["bls-clear-cofactor"][1], scope["expected_statement"])
        self.assertEqual(scope["targets"]["linux-riscv64"]["compressed_return_fetch_suffix_hex"], "1300")
        self.assertEqual(scope["targets"]["linux-x86_64-sha"]["step_bound"], 23298045)
        for detail in scope["targets"].values():
            self.assertEqual(detail["entries"], ["crypto_bls_clear_cofactor"])
            self.assertTrue(all((ROOT / path).is_file() for path in detail["statement_modules"].values()))


if __name__ == "__main__":
    unittest.main()
