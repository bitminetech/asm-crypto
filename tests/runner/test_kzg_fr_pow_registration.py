#!/usr/bin/env python3
"""Check that the KZG scalar-field power receipt authorizes only the exponentiation routine."""

import json
from pathlib import Path
import sys
from tempfile import TemporaryDirectory
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parent))
from hmac_equal import KZG_FR_POW, expected_statement, source_digest, validate_fr_pow_requirements
from tick_tables import ISAS, table

ROOT = Path(__file__).resolve().parents[2]
LEAF = "crypto_kzg_fr_pow"
SIBLING = "crypto_kzg_fr_inverse"
CALLER = "crypto_kzg_recover_cells_and_kzg_proofs"


class KzgFrPowRegistrationTests(unittest.TestCase):
    def test_ci_runs_the_registered_proof(self):
        ci = (ROOT / ".github/workflows/ci.yml").read_text()
        job = ci.split("  kzg-fr-pow-proofs:\n", 1)[1].split("\n  kzg-fr-to-bytes-proofs:", 1)[0]
        self.assertIn("tests/runner/check_kzg_fr_pow_supporting_proofs.sh", job)
        self.assertIn("hmac_equal.py check --kzg-fr-pow", job)
        self.assertIn("vars.KZG_FR_POW_EXPECTED_MANIFEST_B64", job)
        self.assertIn("vars.KZG_FR_POW_EXPECTED_MANIFEST_SHA256", job)
        self.assertNotIn("if: vars.KZG_FR_POW_EXPECTED_MANIFEST", job)
        pins = (ROOT / ".github/workflows/arm64-equal-pin.yml").read_text()
        self.assertNotIn("if: vars.KZG_FR_POW_EXPECTED_MANIFEST", pins)
        self.assertIn("hmac_equal.py verify --kzg-fr-pow", pins)
        self.assertIn("name: kzg-fr-pow-equal-checked", pins)

    def test_claim_matches_scope(self):
        scope = json.loads((ROOT / "lean/verification-scope.json").read_text())["kzg_fr_pow_equal"]
        self.assertEqual(KZG_FR_POW.claims, {
            target: {"profile": entry["abi"], "theorems": entry["theorems"]}
            for target, entry in scope["targets"].items()
        })
        baseline = {
            "linux-arm64", "linux-x86_64", "linux-riscv64",
            "windows-arm64", "windows-x86_64", "macos-arm64", "macos-x86_64",
        }
        sha = {f"{target}-sha" for target in baseline - {"linux-riscv64"}}
        self.assertEqual(set(scope["targets"]), baseline | sha)
        bindings = {
            "arm64": ("AAPCS64", "ARM64", "ARMQualified"),
            "x86_64": ("System V AMD64", "X86_64", "X86Equal"),
            "riscv64": ("RV64GC LP64D", "RISCV64", "RISCVEqual"),
        }
        for name, target in scope["targets"].items():
            with self.subTest(target=name):
                isa = name.removesuffix("-sha").split("-", 1)[1]
                abi, namespace, module_name = bindings[isa]
                module = f"lean/Proofs/KzgFrPow/{module_name}.lean"
                self.assertEqual(target["abi"], abi)
                self.assertEqual(target["entries"], [LEAF])
                self.assertEqual(target["theorems"], {LEAF: f"Crypto.Kzg.FrPow.{namespace}.kzg_fr_pow.equal"})
                self.assertEqual(target["statement_modules"], {LEAF: module})
                self.assertTrue((ROOT / module).is_file())

        validate_fr_pow_requirements(ROOT, KZG_FR_POW)
        self.assertEqual(scope["proof_id"], "equal")
        self.assertEqual(scope["expected_statement"], "tests/runner/lean/ExpectedKzgFrPow.lean")
        statement = expected_statement(KZG_FR_POW)
        self.assertEqual(statement, (ROOT / scope["expected_statement"]).read_text())
        for _, namespace, _ in bindings.values():
            with self.subTest(statement_namespace=namespace):
                body = statement.split(f"namespace {namespace}\n", 1)[1].split(f"\nend {namespace}", 1)[0]
                self.assertIn("example : Stateless.Equal kzg_fr_pow.requirements := kzg_fr_pow.equal", body)
        self.assertNotIn(SIBLING.removeprefix("crypto_"), statement)

    def test_only_the_leaf_with_all_native_results_gets_a_tick(self):
        with TemporaryDirectory() as directory:
            results = Path(directory)
            for target in KZG_FR_POW.claims:
                (results / f"results-{target}.txt").write_text(f"FUNCTION {CALLER} PASS\n")
            claims = {target: set(entry["theorems"]) for target, entry in KZG_FR_POW.claims.items()}
            graphs = {isa: {LEAF: {CALLER}, SIBLING: {CALLER}} for isa, _ in ISAS}
            roles = {CALLER: "L2"}
            def row(symbol):
                return table(symbol, "L0", results, graphs, roles, kzg_fr_pow_claims=claims)
            self.assertIn("| ARM64 | ✅ | ✅ | ✅ | ✅ |", row(LEAF))
            self.assertIn("| ARM64 | ✅ | ✅ | ✅ |  |", row(SIBLING))
            claims["windows-arm64"].remove(LEAF)
            self.assertIn("| ARM64 | ✅ | ✅ | ✅ |  |", row(LEAF))
            claims["windows-arm64"].add(LEAF)
            (results / "results-windows-arm64.txt").unlink()
            self.assertIn("| ARM64 | ✅ |  | ✅ |  |", row(LEAF))

    def test_digest_rejects_incomplete_results_tables(self):
        with TemporaryDirectory() as directory:
            root = Path(directory)
            doc = root / KZG_FR_POW.documentation
            doc.parent.mkdir(parents=True)
            text = (ROOT / KZG_FR_POW.documentation).read_text()
            doc.write_text(text)
            original = source_digest(root, doc, KZG_FR_POW)
            heading = f"### `{LEAF}`"
            doc.write_text(text.replace(heading, "### `missing`"))
            with self.assertRaisesRegex(ValueError, "unrecognized .* Results content"):
                source_digest(root, doc, KZG_FR_POW)
            prefix, leaf_table = text.split(heading, 1)
            doc.write_text(prefix + heading + leaf_table.replace("| ARM64 | ✅ | ✅ | ✅ |  |",
                                                                  "| ARM64 | ✅ | ✅ | ✅ | ✅ |", 1))
            self.assertEqual(source_digest(root, doc, KZG_FR_POW), original)


if __name__ == "__main__":
    unittest.main()
