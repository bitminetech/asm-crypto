"""Check registration and isolation of output-first Fp2 receipts."""
import json
from pathlib import Path
import sys
import unittest
from tempfile import TemporaryDirectory

sys.path.insert(0, str(Path(__file__).resolve().parent))
import hmac_equal as equal
from tick_tables import table


class CompatibilityTests(unittest.TestCase):
    def test_contracts(self):
        scope = json.loads((equal.ROOT / "lean/verification-scope.json").read_text())
        proofs = [p for p in vars(equal).values() if isinstance(p, equal.Fp2CompatProof)]
        self.assertTrue(proofs)
        for proof in proofs:
            with self.subTest(proof=proof.name):
                leaf, = proof.functions
                key = leaf.removeprefix("crypto_")
                entry = scope[key + "_equal"]
                self.assertEqual(len(proof.claims), 13)
                self.assertEqual(len(proof.theorems), 3)
                self.assertEqual(proof.claims, {
                    target: {"profile": row["abi"], "theorems": row["theorems"]}
                    for target, row in entry["targets"].items()
                })
                for row in entry["targets"].values():
                    self.assertEqual(row["entries"], [leaf])
                    self.assertTrue((equal.ROOT / row["statement_modules"][leaf]).is_file())
                standard = getattr(equal, key.removesuffix("_compat").upper())
                self.assertTrue(standard.theorems.isdisjoint(proof.theorems))
                self.assertIn("sailTransfer.specification.requirements", equal.expected_statement(proof))
                equal.source_digest(equal.ROOT, equal.ROOT / proof.documentation, proof)
                for workflow, action in (("ci", "check"), ("arm64-equal-pin", "verify")):
                    text = (equal.ROOT / f".github/workflows/{workflow}.yml").read_text()
                    self.assertIn(f"hmac_equal.py {action} --{proof.name} ", text)
                    self.assertIn("vars." + entry["expected_manifest_sha256_variable"], text)

    def test_direct_results_required(self):
        with TemporaryDirectory() as tmp:
            root = Path(tmp)
            proof = equal.BLS_FP2_ADD_COMPAT
            leaf, = proof.functions
            graphs = {isa: {} for isa in ("arm64", "x86_64", "riscv64")}
            claims = {t: set(r["theorems"]) for t, r in proof.claims.items()}

            def render():
                return table(leaf, "L0", root, graphs, {}, bls_fp2_add_compat_claims=claims)

            self.assertNotIn("✅", render())
            for target in claims:
                (root / f"results-{target}.txt").write_text(f"FUNCTION {leaf} PASS\n")
            self.assertIn("| ARM64 | ✅ | ✅ | ✅ | ✅ |", render())
            del claims["windows-arm64"]
            self.assertIn("| ARM64 | ✅ | ✅ | ✅ |  |", render())


if __name__ == "__main__":
    unittest.main()
