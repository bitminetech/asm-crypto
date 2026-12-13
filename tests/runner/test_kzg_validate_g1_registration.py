#!/usr/bin/env python3
"""Bind the checked equality to the KZG validator and its thirteen profiles."""

import json
from pathlib import Path
import sys
from tempfile import TemporaryDirectory
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parent))
from hmac_equal import KZG_VALIDATE_G1, expected_statement, validate_kzg_validate_g1_requirements
from tick_tables import ISAS, table

ROOT = Path(__file__).resolve().parents[2]
LEAF = "crypto_kzg_validate_g1"
CALLER = "crypto_kzg_verify_kzg_proof"
SIBLING = "crypto_kzg_challenge"


class KzgValidateG1RegistrationTests(unittest.TestCase):
    def test_proof_scope_matches_linked_profiles(self):
        validate_kzg_validate_g1_requirements(ROOT, KZG_VALIDATE_G1)
        scope = json.loads((ROOT / "lean/verification-scope.json").read_text())["kzg_validate_g1_equal"]
        self.assertEqual(len(scope["targets"]), 13)
        self.assertEqual(len(scope["arm64_fpcr"]), 3)
        self.assertEqual(scope["targets"]["linux-riscv64"]["compressed_return_fetch_suffix_hex"], "1300")
        for target in scope["targets"].values():
            self.assertEqual(target["entries"], [LEAF])
            self.assertTrue((ROOT / target["statement_modules"][LEAF]).is_file())
        statement = expected_statement(KZG_VALIDATE_G1)
        for term in ("validateKzgG1Point", "SailExecution", "riscvFetchSuffix", "leftFPCR rightFPCR",
                     "LinkedSchedule (family c.adx base) c.outer"):
            self.assertIn(term, statement)

    def test_workflows_produce_and_consume_only_the_pinned_validator_receipt(self):
        ci = (ROOT / ".github/workflows/ci.yml").read_text()
        job = ci.split("  kzg-validate-g1-proofs:\n", 1)[1].split("\n  bls-key-validate-point-proofs:", 1)[0]
        self.assertIn("test_kzg_validate_g1_registration.py", job)
        self.assertIn("hmac_equal.py check --kzg-validate-g1", job)
        self.assertIn("vars.KZG_VALIDATE_G1_EXPECTED_MANIFEST_SHA256", job)
        self.assertIn("--kzg-validate-g1-equal-receipt proof-downloads/kzg-validate-g1-proof-checks/", ci)
        protected = (ROOT / ".github/workflows/arm64-equal-pin.yml").read_text()
        self.assertIn("trusted/tests/runner/hmac_equal.py verify --kzg-validate-g1", protected)
        self.assertIn("checked/checked-equal-kzg-validate-g1.json", protected)

    def test_tick_requires_own_claim_and_all_supported_os_results(self):
        with TemporaryDirectory() as directory:
            results = Path(directory)
            for profile in KZG_VALIDATE_G1.claims:
                (results / f"results-{profile}.txt").write_text(f"FUNCTION {CALLER} PASS\n")
            claims = {profile: set(values["theorems"]) for profile, values in KZG_VALIDATE_G1.claims.items()}
            graphs = {isa: {leaf: {CALLER} for leaf in (LEAF, SIBLING)} for isa, _ in ISAS}
            roles = {CALLER: "L2"}

            def row(leaf, validated):
                return table(leaf, "L0", results, graphs, roles, kzg_validate_g1_claims=validated)

            self.assertIn("| ARM64 | ✅ | ✅ | ✅ | ✅ |", row(LEAF, claims))
            self.assertIn("| ARM64 | ✅ | ✅ | ✅ |  |", row(SIBLING, claims))
            self.assertIn("| ARM64 | ✅ | ✅ | ✅ |  |", row(LEAF, {}))
            del claims["windows-arm64"]
            self.assertIn("| ARM64 | ✅ | ✅ | ✅ |  |", row(LEAF, claims))
            (results / "results-windows-arm64.txt").unlink()
            self.assertIn("| ARM64 | ✅ |  | ✅ |  |", row(LEAF, claims))


if __name__ == "__main__":
    unittest.main()
