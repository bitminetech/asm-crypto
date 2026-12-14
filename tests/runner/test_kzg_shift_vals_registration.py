#!/usr/bin/env python3
"""Check that a ShiftVals receipt upgrades only the local shift routine."""

import json
from pathlib import Path
import sys
from tempfile import TemporaryDirectory
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parent))
from hmac_equal import KZG_SHIFT_VALS, expected_statement
from tick_tables import ISAS, table

ROOT = Path(__file__).resolve().parents[2]
SHIFT = "crypto_kzg_shift_vals"
MULTIPLY = "crypto_kzg_fr_mul"
COSET = "crypto_kzg_coset_fft"
CELLS = "crypto_kzg_compute_cells"


class KzgShiftValsRegistrationTests(unittest.TestCase):
    def test_producer_and_trusted_verifier_use_shift_vals_receipt(self):
        ci = (ROOT / ".github/workflows/ci.yml").read_text()
        self.assertEqual(ci.count("  kzg-shift-vals-proofs:\n"), 1)
        job = ci.split("  kzg-shift-vals-proofs:\n", 1)[1].split("\n  kzg-fr-pow-proofs:", 1)[0]
        self.assertIn("tests/runner/check_kzg_shift_vals_supporting_proofs.sh", job)
        self.assertIn("hmac_equal.py check --kzg-shift-vals", job)
        self.assertIn("vars.KZG_SHIFT_VALS_EXPECTED_MANIFEST_B64", job)
        self.assertIn("vars.KZG_SHIFT_VALS_EXPECTED_MANIFEST_SHA256", job)
        pins = (ROOT / ".github/workflows/arm64-equal-pin.yml").read_text()
        self.assertIn("hmac_equal.py verify --kzg-shift-vals", pins)
        self.assertIn("name: kzg-shift-vals-equal-checked", pins)
        self.assertIn("KZG_SHIFT_VALS_PROOFS_RESULT: ${{ needs.kzg-shift-vals-proofs.result }}", ci)
        self.assertIn(
            'if [ "$KZG_SHIFT_VALS_PROOFS_RESULT" = success ] && [ -f '
            "proof-downloads/kzg-shift-vals-proof-checks/checked-equal-kzg-shift-vals.json ]; then",
            ci,
        )
        self.assertIn("--evidence proof-downloads/kzg-shift-vals-proof-checks", pins)
        gate = "contains(fromJSON(steps.candidate.outputs.successful_jobs), 'kzg-shift-vals-proofs')"
        self.assertEqual(pins.count(gate), 2)

    def test_registered_claim_is_local_to_shift_vals(self):
        scope = json.loads((ROOT / "lean/verification-scope.json").read_text())["kzg_shift_vals_equal"]
        profiles = {f"{system}-{isa}{variant}" for system in ("linux", "windows", "macos")
                    for isa in ("x86_64", "arm64") for variant in ("", "-sha")}
        self.assertEqual(set(KZG_SHIFT_VALS.claims), profiles | {"linux-riscv64"})
        self.assertEqual(KZG_SHIFT_VALS.claims, {
            platform: {"profile": row["abi"], "theorems": row["theorems"]}
            for platform, row in scope["targets"].items()
        })
        for target in scope["targets"].values():
            self.assertEqual(target["entries"], [SHIFT])
            self.assertTrue(all((ROOT / path).is_file() for path in target["statement_modules"].values()))
        self.assertNotIn(MULTIPLY.removeprefix("crypto_"), expected_statement(KZG_SHIFT_VALS))

    def test_sparse_receipt_requires_results_on_all_platforms(self):
        with TemporaryDirectory() as directory:
            results = Path(directory)
            for platform in KZG_SHIFT_VALS.claims:
                (results / f"results-{platform}.txt").write_text(f"FUNCTION {CELLS} PASS\n")
            claims = {platform: set(row["theorems"]) for platform, row in KZG_SHIFT_VALS.claims.items()}
            graphs = {isa: {SHIFT: {COSET}, COSET: {CELLS}, MULTIPLY: {SHIFT}} for isa, _ in ISAS}

            def row(symbol):
                return table(symbol, "L0", results, graphs, {CELLS: "L2"}, kzg_shift_vals_claims=claims)

            self.assertIn("| ARM64 | ✅ | ✅ | ✅ | ✅ |", row(SHIFT))
            self.assertIn("| ARM64 | ✅ | ✅ | ✅ |  |", row(MULTIPLY))
            self.assertIn("| ARM64 | ✅ | ✅ | ✅ |  |", row(COSET))
            (results / "results-windows-arm64.txt").unlink()
            self.assertIn("| ARM64 | ✅ |  | ✅ |  |", row(SHIFT))


if __name__ == "__main__":
    unittest.main()
