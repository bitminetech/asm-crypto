#!/usr/bin/env python3
"""Check that Ed25519 hash evidence rejects malformed provenance and missing results."""

import json
from pathlib import Path
import sys
from tempfile import TemporaryDirectory
import unittest
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parent))
import check_ed25519_hash_linked_images as images
from ed25519_hash_evidence import BRIDGE, FPCR, SAIL, validate_audits
from hmac_equal import ED25519_HASH, expected_statement, validate_ed25519_hash_requirements
from tick_tables import ISAS, table

ROOT = Path(__file__).resolve().parents[2]
ENTRY = "crypto_ed25519_hash"
SCOPE = ROOT / "lean/verification-scope.json"


class Ed25519HashRegistrationTests(unittest.TestCase):
    def setUp(self):
        self.scope = json.loads(SCOPE.read_text())
        self.registration = self.scope["ed25519_hash_equal"]

    def test_profiles_and_typed_roots(self):
        validate_ed25519_hash_requirements(ROOT, ED25519_HASH)
        self.assertEqual(len(self.registration["targets"]), 13)
        self.assertEqual(sum(target.endswith("-sha") for target in self.registration["targets"]), 6)
        statement = expected_statement(ED25519_HASH)
        for name in ED25519_HASH.theorems:
            theorem = name.removeprefix("Crypto.Ed25519.Hash.")
            self.assertIn(theorem, statement)
            self.assertIn(theorem.removesuffix(".equal") + ".requirements", statement)

    def test_manifest_rejects_missing_profile_wrong_relocation_and_wrong_reference(self):
        modifiers = (
            lambda scope: scope["targets"].pop("windows-x86_64-sha"),
            lambda scope: scope["targets"]["windows-x86_64-sha"].update(link_profile="windowsBaseline"),
            lambda scope: scope["targets"]["linux-riscv64"].update(compressed_return_fetch_suffix_hex="0000"),
            lambda scope: scope["reference"].update(ethlib_commit="0" * 40),
        )
        doc = ROOT / ED25519_HASH.documentation
        with TemporaryDirectory() as temp:
            root = Path(temp)
            copy = root / ED25519_HASH.documentation
            copy.parent.mkdir(parents=True)
            copy.write_text(doc.read_text())
            scope_file = root / SCOPE.relative_to(ROOT)
            scope_file.parent.mkdir()
            for modify in modifiers:
                with self.subTest(modifier=modify):
                    scope = json.loads(SCOPE.read_text())
                    modify(scope["ed25519_hash_equal"])
                    scope_file.write_text(json.dumps(scope))
                    with self.assertRaises(ValueError):
                        validate_ed25519_hash_requirements(root, ED25519_HASH)

    def test_results_require_both_production_callers(self):
        with TemporaryDirectory() as temp:
            results = Path(temp)
            claims = {target: {ENTRY} for target in ED25519_HASH.claims}
            callers = ("crypto_ed25519_sign", "crypto_ed25519_verify")
            graphs = {isa: {ENTRY: set(callers)} for isa, _ in ISAS}
            for target in claims:
                (results / f"results-{target}.txt").write_text(
                    "".join(f"FUNCTION {caller} PASS\n" for caller in callers))
            roles = {ENTRY: "L0", **dict.fromkeys(callers, "L2")}
            self.assertIn("| ARM64 | ✅ | ✅ | ✅ | ✅ |",
                          table(ENTRY, "L0", results, graphs, roles, ed25519_hash_claims=claims))
            (results / "results-windows-arm64.txt").write_text(f"FUNCTION {callers[0]} PASS\n")
            self.assertIn("| ARM64 | ✅ |  | ✅ |  |",
                          table(ENTRY, "L0", results, graphs, roles, ed25519_hash_claims=claims))

    def test_rejects_forged_axiom_or_missing_positive_machine_evidence(self):
        claims = ED25519_HASH.theorems
        audit = "".join(f"AXIOMS PASS {name}: [propext, Classical.choice, Quot.sound]\n" for name in claims)
        positive = audit + f"SAIL CLAIM PASS {SAIL}\nFPCR CLAIM PASS {FPCR}\n"
        with TemporaryDirectory() as temp:
            out = Path(temp)
            (out / "ed25519-hash-typed.log").touch()
            (out / "ed25519-hash-bridge-axioms.log").write_text(
                "".join(f"AXIOMS PASS {name}: []\n" for name in BRIDGE))
            log = out / "ed25519-hash-axioms.log"
            log.write_text(positive)
            validate_audits(out, claims, replay=False)
            for malformed in (audit, positive.replace("SAIL CLAIM PASS", "SAIL CLAIM SKIP"),
                              positive.replace("FPCR CLAIM PASS", "FPCR CLAIM SKIP"),
                              positive.replace("Quot.sound", "sorryAx")):
                log.write_text(malformed)
                with self.assertRaises(ValueError):
                    validate_audits(out, claims, replay=False)

    def test_rejects_mutated_wrapper_instruction(self):
        original = images.image

        def malformed(root, isa, os_name, variant):
            instructions, suffix = original(root, isa, os_name, variant)
            instructions[0] = bytes([instructions[0][0] ^ 1]) + instructions[0][1:]
            return instructions, suffix

        with patch.object(images, "image", side_effect=malformed):
            with self.assertRaisesRegex(ValueError, "differs from Lean"):
                images.check(ROOT / "build")


if __name__ == "__main__":
    unittest.main()

