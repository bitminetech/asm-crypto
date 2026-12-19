import json
import sys
import unittest
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))

from hmac_equal import BLS_ETH_FAST_AGGREGATE_VERIFY, MODULAR_PROOFS, expected_statement
from proof_replay_evidence import RECIPES


ROOT = Path(__file__).resolve().parents[2]


class EthFastAggregateVerifyRegistrationTests(unittest.TestCase):
    def test_producers_and_detached_verifiers(self):
        ci = (ROOT / ".github/workflows/ci.yml").read_text()
        trusted = (ROOT / ".github/workflows/arm64-equal-pin.yml").read_text()
        needs, = (line for line in ci.splitlines() if "needs: [supporting-proofs," in line)
        for proof in (BLS_ETH_FAST_AGGREGATE_VERIFY,):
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
        for proof, suffix in ((BLS_ETH_FAST_AGGREGATE_VERIFY, "1300"),):
            stem = proof.name.replace("-", "_")
            statement = expected_statement(proof)
            self.assertEqual(statement.count(f":= {stem}.equal"), 3)
            self.assertEqual(statement.count(f":= ADX.{stem}.equal"), 1)
            self.assertEqual(proof.functions, ("crypto_" + stem,))
            self.assertIn(proof.functions[0], proof.result_functions)
            self.assertEqual(len(proof.claims), 13)
            self.assertEqual(len(proof.targets), 7)
            scope = registry[stem + "_equal"]
            self.assertEqual(scope["callees"], ["crypto_bls_fast_verify"])
            self.assertIn(scope["reference"]["upstream_entry"], statement)
            self.assertEqual(RECIPES[proof.name][0], "Proofs." + proof.namespace + "Equal")
            self.assertEqual(RECIPES[proof.name][1], scope["expected_statement"])
            self.assertEqual(scope["targets"]["linux-riscv64"]["compressed_return_fetch_suffix_hex"], suffix)
            for target, detail in scope["targets"].items():
                self.assertEqual(proof.claims[target], {"profile": detail["abi"], "theorems": detail["theorems"]})
                self.assertEqual(detail["entries"], list(proof.functions))
                bound = detail["step_bound"]
                for key, number in detail.items():
                    if key.endswith("_steps"):
                        bound = bound.replace(key, str(number))
                self.assertIn(bound.replace("key_count", "c.info.layout.keys.count").replace("worker_steps", "(c.info.hash fit).plan.workerCost"), statement)
                self.assertIn(f"specification.stepBound c = {detail['short_steps']}", statement)
                self.assertIn(f"specification.stepBound c = {detail['empty_steps']}", statement)
                self.assertIn(str(detail["stack_bytes"] - (8 if "x86_64" in target else 0)), statement)
                self.assertTrue(all((ROOT / path).is_file() for path in detail["statement_modules"].values()))


if __name__ == "__main__":
    unittest.main()
