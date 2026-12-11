#!/usr/bin/env python3
"""Verify that the SHA-512 init receipt authorizes only its registered claim."""

import json
from pathlib import Path
from tempfile import TemporaryDirectory
import unittest
from unittest.mock import patch
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from tick_tables import ISAS, table
from hmac_equal import SHA512_INIT, evidence, source_digest


class SHA512InitRegistrationTests(unittest.TestCase):
    def test_receipt_scope_and_native_vector_gate(self):
        targets = {"linux-arm64", "linux-x86_64", "macos-arm64", "macos-x86_64",
                   "windows-arm64", "windows-x86_64"}
        self.assertEqual(set(SHA512_INIT.claims), targets | {target + "-sha" for target in targets} |
                         {"linux-riscv64"})
        root = Path(__file__).resolve().parents[2]
        scope = json.loads((root / "lean/verification-scope.json").read_text())["sha512_init_equal"]
        self.assertEqual(SHA512_INIT.claims, {
            target: {"profile": entry["abi"], "theorems": entry["theorems"]}
            for target, entry in scope["targets"].items()
        })
        claims = {target: set(claim["theorems"]) for target, claim in SHA512_INIT.claims.items()}
        self.assertTrue(all(functions == {"crypto_sha512_init"} for functions in claims.values()))
        graphs = {isa: {} for isa, _ in ISAS}
        with TemporaryDirectory() as tmp:
            results = Path(tmp)
            for target in claims:
                (results / f"results-{target}.txt").write_text(
                    "FUNCTION crypto_sha512_init PASS\nFUNCTION crypto_sha512_update PASS\n")
            init = table("crypto_sha512_init", "L2", results, graphs, {}, sha512_init_claims=claims)
            self.assertIn("| ARM64 | ✅ | ✅ | ✅ | ✅ |", init)
            update = table("crypto_sha512_update", "L2", results, graphs, {}, sha512_init_claims=claims)
            self.assertIn("| ARM64 | ✅ | ✅ | ✅ |  |", update)
            (results / "results-windows-arm64.txt").unlink()
            init = table("crypto_sha512_init", "L2", results, graphs, {}, sha512_init_claims=claims)
            self.assertIn("| ARM64 | ✅ |  | ✅ |  |", init)

    def test_evidence_requires_exact_kernel_and_sail_audits(self):
        theorems = sorted(SHA512_INIT.theorems)
        rv64 = next(name for name in theorems if ".RISCV64." in name)
        axiom_lines = [f"AXIOMS PASS {name}: [propext, Quot.sound, Classical.choice]" for name in theorems]
        sail = f"SAIL CLAIM PASS {rv64}"
        header = "Replaying 1 audited declarations and their dependencies in a fresh kernel"
        kernel_lines = [line for name in theorems for line in (header, f"KERNEL PASS {name}")]
        with TemporaryDirectory() as tmp:
            folder = Path(tmp)
            audit = folder / "sha512-init-axioms.log"
            kernel = folder / "sha512-init-kernel.log"

            def report(axioms, replay):
                audit.write_text("\n".join(axioms) + "\n")
                kernel.write_text("\n".join(replay) + "\n")
                return evidence(folder, folder, folder, SHA512_INIT)

            with patch("hmac_equal.commit", return_value="commit"), \
                 patch("hmac_equal.source_hashes", return_value={}), \
                 patch("check_sha512_init_linked_images.check", return_value={}):
                self.assertEqual(report([*axiom_lines, sail], kernel_lines)["axiom_audit"], theorems)
                with self.assertRaisesRegex(ValueError, "Sail claim audit differs"):
                    report(axiom_lines, kernel_lines)
                with self.assertRaisesRegex(ValueError, "Sail claim audit differs"):
                    report([*axiom_lines, sail, sail], kernel_lines)
                with self.assertRaisesRegex(ValueError, "fresh kernel replay differs"):
                    report([*axiom_lines, sail], kernel_lines[:-1])
                with self.assertRaisesRegex(ValueError, "fresh kernel replay must contain one run"):
                    report([*axiom_lines, sail], kernel_lines[1:])
                with self.assertRaisesRegex(ValueError, "axiom audit lists an unapproved set"):
                    report([axiom_lines[0].replace("propext", "sorryAx"), *axiom_lines[1:], sail], kernel_lines)

    def test_results_normalization_requires_all_documented_tables(self):
        root = Path(__file__).resolve().parents[2]
        source = (root / SHA512_INIT.documentation).read_text()
        with TemporaryDirectory() as tmp:
            root = Path(tmp)
            doc = root / SHA512_INIT.documentation
            doc.parent.mkdir(parents=True)
            doc.write_text(source)
            original = source_digest(root, doc, SHA512_INIT)
            doc.write_text(source.replace("| ARM64 |  |  |  |  |", "| ARM64 | ✅ |  |  |  |", 1))
            self.assertEqual(source_digest(root, doc, SHA512_INIT), original)
            doc.write_text(source.replace("### `crypto_sha512_update`", "### `missing`"))
            with self.assertRaisesRegex(ValueError, "unrecognized sha512-init Results content"):
                source_digest(root, doc, SHA512_INIT)


if __name__ == "__main__":
    unittest.main()
