import json
import sys
import unittest
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))

from hmac_equal import BLS_G2_DOUBLE, expected_statement
from proof_replay_evidence import RECIPES


ROOT = Path(__file__).resolve().parents[2]


class BlsG2DoubleRegistrationTests(unittest.TestCase):
    def test_producer_and_trusted_consumer_require_the_pinned_receipt(self):
        workflow = (ROOT / ".github/workflows/ci.yml").read_text()
        start = workflow.split("  bls-g2-double-proofs:\n", 1)[1]
        job = start.split("\n  bls-g2-neg-proofs:\n", 1)[0]
        refs = [line for line in workflow.splitlines() if "needs: [supporting-proofs," in line]
        self.assertEqual(len(refs), 1)
        self.assertEqual(refs[0].count("bls-g2-double-proofs"), 1)
        self.assertIn("hmac_equal.py check --bls-g2-double", job)
        self.assertIn("BLS_G2_DOUBLE_EXPECTED_MANIFEST_SHA256", job)
        trusted = (ROOT / ".github/workflows/arm64-equal-pin.yml").read_text()
        self.assertIn("hmac_equal.py verify --bls-g2-double", trusted)
        self.assertIn("name: bls-g2-double-equal-checked", trusted)

    def test_only_doubling_is_in_scope(self):
        statement = expected_statement(BLS_G2_DOUBLE)
        self.assertEqual(statement.count(".bls_g2_double.equal"), 4)
        self.assertEqual(len(BLS_G2_DOUBLE.claims), 13)
        self.assertNotIn(".bls_g1_neg.equal", statement)

    def test_scope_binds_each_supported_profile(self):
        scope = json.loads((ROOT / "lean/verification-scope.json").read_text())["bls_g2_double_equal"]
        self.assertEqual(BLS_G2_DOUBLE.claims, {
            target: {"profile": detail["abi"], "theorems": detail["theorems"]}
            for target, detail in scope["targets"].items()
        })
        self.assertEqual(RECIPES["bls-g2-double"][1], scope["expected_statement"])
        self.assertEqual(scope["targets"]["linux-riscv64"]["compressed_return_fetch_suffix_hex"], "0100")
        self.assertEqual(scope["targets"]["linux-x86_64-sha"]["step_bound"], 9528)
        for detail in scope["targets"].values():
            self.assertEqual(detail["entries"], ["crypto_bls_g2_double"])
            self.assertTrue(all((ROOT / path).is_file() for path in detail["statement_modules"].values()))


if __name__ == "__main__":
    unittest.main()
