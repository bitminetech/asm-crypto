#!/usr/bin/env python3
"""Check that the BLS bls-eth-aggregate-pubkeys proof has the expected profile coverage."""

import json
from pathlib import Path
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parent))
from hmac_equal import BLS_ETH_AGGREGATE_PUBKEYS, expected_statement
from hmac_equal import MODULAR_PROOFS, validate_bls_eth_aggregate_pubkeys_requirements

ROOT = Path(__file__).resolve().parents[2]
LEAF = "crypto_bls_eth_aggregate_pubkeys"


class BlsEthAggregatePubkeysRegistrationTests(unittest.TestCase):
    def test_ci_runs_the_registered_proof(self):
        ci = (ROOT / ".github/workflows/ci.yml").read_text()
        job = ci.split("  bls-eth-aggregate-pubkeys-proofs:\n", 1)[1].split("\n  bls-aggregate-keys-proofs:", 1)[0]
        self.assertIn("tests/runner/check_bls_eth_aggregate_pubkeys_supporting_proofs.sh", job)
        results_needs = next(line for line in ci.splitlines() if line.startswith("    needs: [supporting-proofs,"))
        self.assertEqual(results_needs.count("bls-eth-aggregate-pubkeys-proofs"), 1)
        self.assertIn("hmac_equal.py check --bls-eth-aggregate-pubkeys", job)
        self.assertIn("vars.BLS_ETH_AGGREGATE_PUBKEYS_EXPECTED_MANIFEST_B64", job)
        self.assertIn("vars.BLS_ETH_AGGREGATE_PUBKEYS_EXPECTED_MANIFEST_SHA256", job)
        self.assertNotIn("if: vars.BLS_ETH_AGGREGATE_PUBKEYS_EXPECTED_MANIFEST", job)
        pins = (ROOT / ".github/workflows/arm64-equal-pin.yml").read_text()
        self.assertNotIn("if: vars.BLS_ETH_AGGREGATE_PUBKEYS_EXPECTED_MANIFEST", pins)
        self.assertIn("hmac_equal.py verify --bls-eth-aggregate-pubkeys", pins)
        self.assertIn("name: bls-eth-aggregate-pubkeys-equal-checked", pins)

    def test_claim_matches_scope(self):
        scope = json.loads((ROOT / "lean/verification-scope.json").read_text())["bls_eth_aggregate_pubkeys_equal"]
        self.assertEqual(BLS_ETH_AGGREGATE_PUBKEYS.claims, {
            target: {"profile": entry["abi"], "theorems": entry["theorems"]}
            for target, entry in scope["targets"].items()
        })
        self.assertEqual(len(BLS_ETH_AGGREGATE_PUBKEYS.claims), 13)
        for target in scope["targets"].values():
            self.assertEqual(target["entries"], [LEAF])
            self.assertTrue(all((ROOT / path).is_file() for path in target["statement_modules"].values()))
        statement = expected_statement(BLS_ETH_AGGREGATE_PUBKEYS)
        self.assertEqual(statement.count("bls_eth_aggregate_pubkeys.equal"), 3)
        self.assertIn("ethAggregatePubkeys ks.toArray", statement)
        self.assertIn("NativeRun env.schedule", statement)
        self.assertEqual(len(BLS_ETH_AGGREGATE_PUBKEYS.targets), 7)
        self.assertEqual(BLS_ETH_AGGREGATE_PUBKEYS.functions, (LEAF,))
        self.assertIs(MODULAR_PROOFS["bls-eth-aggregate-pubkeys"], BLS_ETH_AGGREGATE_PUBKEYS)
        validate_bls_eth_aggregate_pubkeys_requirements(ROOT, BLS_ETH_AGGREGATE_PUBKEYS)
        for claim in BLS_ETH_AGGREGATE_PUBKEYS.theorems:
            self.assertTrue(claim.endswith(".bls_eth_aggregate_pubkeys.equal"))
        self.assertEqual(len(BLS_ETH_AGGREGATE_PUBKEYS.theorems), 3)


if __name__ == "__main__":
    unittest.main()
