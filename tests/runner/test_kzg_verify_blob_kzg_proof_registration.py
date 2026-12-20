import json
import sys
import unittest
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))

from hmac_equal import KZG_VERIFY_BLOB_KZG_PROOF, MODULAR_PROOFS, expected_statement
from proof_replay_evidence import RECIPES


ROOT = Path(__file__).resolve().parents[2]


class VerifyBlobKzgProofRegistrationTests(unittest.TestCase):
    def test_producers_and_detached_verifiers(self):
        ci = (ROOT / ".github/workflows/ci.yml").read_text()
        trusted = (ROOT / ".github/workflows/arm64-equal-pin.yml").read_text()
        needs, = (line for line in ci.splitlines() if "needs: [supporting-proofs," in line)
        for proof in (KZG_VERIFY_BLOB_KZG_PROOF,):
            name = proof.name
            prefix = name.upper().replace("-", "_")
            self.assertIs(MODULAR_PROOFS[name], proof)
            self.assertEqual(needs.count(name + "-proofs"), 1)
            job = ci.split(f"  {name}-proofs:\n", 1)[1].split("\n  bls-", 1)[0]
            self.assertIn(f"proofs: --{name}", job)
            self.assertIn(f"hmac_equal.py check --{name}", job)
            self.assertIn(f"{prefix}_EXPECTED_MANIFEST_SHA256", job)
            self.assertIn(f"--modular-equal-receipt {name} proof-downloads/{name}-proof-checks/checked-equal-{name}.json", ci)
            self.assertEqual(trusted.count(f"hmac_equal.py verify --{name} "), 1)
            self.assertEqual(trusted.count(f"name: {name}-equal-checked"), 1)

    def test_statements_scopes_and_profiles(self):
        registry = json.loads((ROOT / "lean/verification-scope.json").read_text())
        for proof, suffix in ((KZG_VERIFY_BLOB_KZG_PROOF, "3571"),):
            stem = proof.name.replace("-", "_")
            statement = expected_statement(proof)
            self.assertEqual(statement.count(f":= {stem}.equal"), 3)
            self.assertEqual(statement.count(f":= ADX.{stem}.equal"), 1)
            self.assertEqual(proof.functions, ("crypto_" + stem,))
            self.assertIn(proof.functions[0], proof.result_functions)
            self.assertEqual(len(proof.claims), 13)
            self.assertEqual(len(proof.targets), 7)
            scope = registry[stem + "_equal"]
            self.assertEqual(scope["callees"], ["crypto_kzg_validate_g1", "crypto_kzg_blob_to_poly", "crypto_kzg_challenge", "crypto_kzg_evaluate", "crypto_kzg_verify_impl"])
            self.assertIn(scope["reference"]["upstream_entry"], statement)
            self.assertEqual(RECIPES[proof.name][0], "Proofs." + proof.module)
            self.assertEqual(RECIPES[proof.name][1], scope["expected_statement"])
            self.assertEqual(scope["targets"]["linux-riscv64"]["compressed_return_fetch_suffix_hex"], suffix)
            for target, detail in scope["targets"].items():
                self.assertEqual(proof.claims[target], {"profile": detail["abi"], "theorems": detail["theorems"]})
                self.assertEqual(detail["entries"], list(proof.functions))
                if "arm64" in target:
                    self.assertEqual(detail["step_bound"], "114164074 + Crypto.Kzg.Challenge.ARM64.Accelerated.budget")
                    self.assertIn(".stepBound c = 114164074 +", statement)
                    self.assertIn("Crypto.Kzg.Challenge.ARM64.Accelerated.budget", statement)
                else:
                    self.assertIn(f".stepBound c = {detail['step_bound']}", statement)
                self.assertIn(str(detail["stack_bytes"] - (8 if "x86_64" in target else 0)), statement)
                self.assertTrue(all((ROOT / path).is_file() for path in detail["statement_modules"].values()))


if __name__ == "__main__":
    unittest.main()
