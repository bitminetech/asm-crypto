#!/usr/bin/env python3
"""Check that the KZG roots-of-unity receipt authorizes only the roots-of-unity routine."""

import json
from pathlib import Path
import sys
from tempfile import TemporaryDirectory
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parent))
from hmac_equal import (
    KZG_ROOTS_OF_UNITY,
    expected_statement,
    source_digest,
    validate_roots_requirements,
)
from tick_tables import ISAS, table

ROOT = Path(__file__).resolve().parents[2]
LEAF = "crypto_kzg_roots_of_unity"
SIBLING = "crypto_kzg_fr_pow"
CALLER = "crypto_kzg_domain"


class KzgRootsOfUnityRegistrationTests(unittest.TestCase):
    def test_rv_interpolation_preserves_the_order_pointer(self):
        from check_kzg_roots_of_unity_linked_images import rv_order_address
        caller = "crypto_kzg_interpolate"
        setup = bytes.fromhex("aa85 970a0000 938aaa59 5685")
        self.assertEqual(rv_order_address(caller, 0x63980, setup), 0x63f10)
        for index in (0, 2, 3, 6, 7, 8, 10):
            bad = bytearray(setup)
            bad[index] ^= 1
            with self.assertRaises(ValueError):
                rv_order_address(caller, 0x63980, bad)

    def test_ci_runs_the_registered_proof(self):
        ci = (ROOT / ".github/workflows/ci.yml").read_text()
        job = ci.split("  kzg-roots-of-unity-proofs:\n", 1)[1].split("\n  kzg-fr-to-bytes-proofs:", 1)[0]
        self.assertIn("tests/runner/check_kzg_roots_of_unity_supporting_proofs.sh", job)
        self.assertIn("hmac_equal.py check --kzg-roots-of-unity", job)
        self.assertIn("vars.KZG_ROOTS_OF_UNITY_EXPECTED_MANIFEST_B64", job)
        self.assertIn("vars.KZG_ROOTS_OF_UNITY_EXPECTED_MANIFEST_SHA256", job)
        self.assertNotIn("if: vars.KZG_ROOTS_OF_UNITY_EXPECTED_MANIFEST", job)
        pins = (ROOT / ".github/workflows/arm64-equal-pin.yml").read_text()
        self.assertNotIn("if: vars.KZG_ROOTS_OF_UNITY_EXPECTED_MANIFEST", pins)
        self.assertIn("hmac_equal.py verify --kzg-roots-of-unity", pins)
        self.assertIn("name: kzg-roots-of-unity-equal-checked", pins)

    def test_claim_matches_scope(self):
        scope = json.loads((ROOT / "lean/verification-scope.json").read_text())["kzg_roots_of_unity_equal"]
        self.assertEqual(KZG_ROOTS_OF_UNITY.claims, {
            target: {"profile": entry["abi"], "theorems": entry["theorems"]}
            for target, entry in scope["targets"].items()
        })
        baseline = {
            "linux-arm64", "linux-x86_64", "linux-riscv64",
            "windows-arm64", "windows-x86_64", "macos-arm64", "macos-x86_64",
        }
        sha = {f"{target}-sha" for target in baseline - {"linux-riscv64"}}
        self.assertEqual(set(scope["targets"]), baseline | sha)
        modules = {"arm64": "ARMEqual", "x86_64": "X86Equal", "riscv64": "RISCVEqual"}
        for name, target in scope["targets"].items():
            with self.subTest(target=name):
                isa = name.removesuffix("-sha").split("-", 1)[1]
                module = f"lean/Proofs/KzgRootsOfUnity/Qualified/{modules[isa]}.lean"
                self.assertEqual(target["entries"], [LEAF])
                self.assertEqual(set(target["theorems"]), {LEAF})
                self.assertEqual(target["statement_modules"], {LEAF: module})
                self.assertTrue((ROOT / module).is_file())

        validate_roots_requirements(ROOT, KZG_ROOTS_OF_UNITY)
        self.assertEqual(scope["expected_statement"], "tests/runner/lean/ExpectedKzgRootsOfUnity.lean")
        statement = expected_statement(KZG_ROOTS_OF_UNITY)
        self.assertEqual(statement, (ROOT / scope["expected_statement"]).read_text())
        for abi in ("ARM", "X86", "RISCV"):
            self.assertIn(f"example : Stateless.Equal {abi} :=", statement)
        self.assertNotIn(SIBLING.removeprefix("crypto_"), statement)

    def test_only_the_leaf_with_all_native_results_gets_a_tick(self):
        with TemporaryDirectory() as directory:
            results = Path(directory)
            for target in KZG_ROOTS_OF_UNITY.claims:
                (results / f"results-{target}.txt").write_text(f"FUNCTION {CALLER} PASS\n")
            claims = {target: set(entry["theorems"]) for target, entry in KZG_ROOTS_OF_UNITY.claims.items()}
            graphs = {isa: {LEAF: {CALLER}, SIBLING: {CALLER}} for isa, _ in ISAS}
            roles = {CALLER: "L2"}
            def row(symbol):
                return table(symbol, "L0", results, graphs, roles, kzg_roots_of_unity_claims=claims)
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
            doc = root / KZG_ROOTS_OF_UNITY.documentation
            doc.parent.mkdir(parents=True)
            text = (ROOT / KZG_ROOTS_OF_UNITY.documentation).read_text()
            doc.write_text(text)
            original = source_digest(root, doc, KZG_ROOTS_OF_UNITY)
            heading = f"### `{LEAF}`"
            doc.write_text(text.replace(heading, "### `missing`"))
            with self.assertRaisesRegex(ValueError, "unrecognized .* Results content"):
                source_digest(root, doc, KZG_ROOTS_OF_UNITY)
            prefix, leaf_table = text.split(heading, 1)
            doc.write_text(prefix + heading + leaf_table.replace("| ARM64 | ✅ | ✅ | ✅ |  |",
                                                                  "| ARM64 | ✅ | ✅ | ✅ | ✅ |", 1))
            self.assertEqual(source_digest(root, doc, KZG_ROOTS_OF_UNITY), original)


if __name__ == "__main__":
    unittest.main()
