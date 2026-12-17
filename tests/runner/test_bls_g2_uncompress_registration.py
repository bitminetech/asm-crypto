import json
import sys
import unittest
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))

from hmac_equal import BLS_G2_UNCOMPRESS, expected_statement
from proof_replay_evidence import RECIPES


ROOT = Path(__file__).resolve().parents[2]


class BlsG2UncompressRegistrationTests(unittest.TestCase):
    def test_producer_and_trusted_verifier_select_the_same_proof(self):
        producer = (ROOT / ".github/workflows/ci.yml").read_text()
        job = producer.split("  bls-g2-uncompress-proofs:\n", 1)[1].split("\n  bls-clear-cofactor-proofs:\n", 1)[0]
        dependencies = [line for line in producer.splitlines() if "needs: [supporting-proofs," in line]
        self.assertEqual(len(dependencies), 1)
        self.assertEqual(dependencies[0].count("bls-g2-uncompress-proofs"), 1)
        self.assertIn("proofs: --bls-g2-uncompress", job)
        self.assertIn("hmac_equal.py check --bls-g2-uncompress", job)
        self.assertIn("BLS_G2_UNCOMPRESS_EXPECTED_MANIFEST_SHA256", job)
        receipts = producer.split('if [ "$BLS_G2_UNCOMPRESS_PROOFS_RESULT"', 1)[1].split(
            '          if [ "$BLS_CLEAR_COFACTOR_PROOFS_RESULT"', 1
        )[0]
        self.assertIn("--modular-equal-receipt bls-g2-uncompress", receipts)
        self.assertNotIn("--bls-g1-add-affine-equal-receipt", receipts)
        trusted = (ROOT / ".github/workflows/arm64-equal-pin.yml").read_text()
        self.assertIn("hmac_equal.py verify --bls-g2-uncompress", trusted)
        self.assertIn("name: bls-g2-uncompress-equal-checked", trusted)

    def test_only_g2_uncompress_is_in_scope(self):
        statement = expected_statement(BLS_G2_UNCOMPRESS)
        self.assertEqual(statement.count(":= image.equal"), 3)
        self.assertEqual(statement.count(":= ADX.image.equal"), 1)
        self.assertEqual(len(BLS_G2_UNCOMPRESS.claims), 13)
        self.assertEqual(len(BLS_G2_UNCOMPRESS.targets), 7)
        self.assertEqual(BLS_G2_UNCOMPRESS.functions, ("crypto_bls_g2_uncompress",))
        self.assertEqual(RECIPES["bls-g2-uncompress"][0], "Proofs.BlsG2UncompressEqual")
        self.assertIn("crypto_bls_g2_uncompress", BLS_G2_UNCOMPRESS.result_functions)

    def test_scope_binds_each_supported_profile(self):
        scope = json.loads((ROOT / "lean/verification-scope.json").read_text())["bls_g2_uncompress_equal"]
        self.assertEqual(BLS_G2_UNCOMPRESS.claims, {
            target: {"profile": detail["abi"], "theorems": detail["theorems"]}
            for target, detail in scope["targets"].items()
        })
        self.assertEqual(RECIPES["bls-g2-uncompress"][1], scope["expected_statement"])
        self.assertEqual(scope["targets"]["linux-riscv64"]["compressed_return_fetch_suffix_hex"], "2571")
        self.assertEqual(scope["targets"]["linux-x86_64-sha"]["step_bound"], 1594051)
        for detail in scope["targets"].values():
            self.assertEqual(detail["entries"], ["crypto_bls_g2_uncompress"])
            self.assertTrue(all((ROOT / path).is_file() for path in detail["statement_modules"].values()))


if __name__ == "__main__":
    unittest.main()
