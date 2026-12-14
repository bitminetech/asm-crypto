import json
from pathlib import Path
import sys
from tempfile import TemporaryDirectory
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parent))
from hmac_equal import P256_MOD_MUL, SECP256K1_MOD_MUL
from tick_tables import ISAS, table

ROOT = Path(__file__).resolve().parents[2]
LEAVES = ("crypto_p256_mod_mul", "crypto_secp256k1_mod_mul")


class ModularMulRegistrationTests(unittest.TestCase):
    def test_multiplication_images_have_distinct_claims(self):
        scope = json.loads((ROOT / "lean/verification-scope.json").read_text())
        for proof, key, leaf in zip(
            (P256_MOD_MUL, SECP256K1_MOD_MUL),
            ("p256_mod_mul_equal", "secp256k1_mod_mul_equal"),
            LEAVES,
        ):
            with self.subTest(leaf=leaf):
                targets = scope[key]["targets"]
                self.assertEqual(len(targets), 13 if proof is SECP256K1_MOD_MUL else 7)
                image = "Ed25519ScalarMulImage" if proof is SECP256K1_MOD_MUL else "P256ModMulImage"
                self.assertEqual(scope[key]["image"], f"lean/Models/{image}.lean")
                self.assertEqual(proof.claims, {
                    target: {"profile": entry["abi"] + (" accelerated" if target.endswith("-sha") else ""), "theorems": entry["theorems"]}
                    for target, entry in targets.items()
                })
                self.assertTrue(all(entry["entries"] == [leaf] for entry in targets.values()))

    def test_shared_image_does_not_share_results_ticks(self):
        caller = "crypto_p256_public_key"
        graphs = {isa: {leaf: {caller} for leaf in LEAVES} for isa, _ in ISAS}
        with TemporaryDirectory() as directory:
            results = Path(directory)
            for target in P256_MOD_MUL.claims:
                (results / f"results-{target}.txt").write_text(f"FUNCTION {caller} PASS\n")
            claims = {target: set(entry["theorems"]) for target, entry in P256_MOD_MUL.claims.items()}
            def row(leaf):
                return table(leaf, "L0", results, graphs, {caller: "L2"}, p256_mod_mul_claims=claims)
            self.assertIn("| ARM64 | ✅ | ✅ | ✅ | ✅ |", row(LEAVES[0]))
            self.assertIn("| ARM64 | ✅ | ✅ | ✅ |  |", row(LEAVES[1]))


if __name__ == "__main__":
    unittest.main()
