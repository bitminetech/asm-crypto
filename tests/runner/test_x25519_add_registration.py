#!/usr/bin/env python3
"""Verify that the X25519 add receipt only authorizes its registered claim."""

import json
from pathlib import Path
import sys
from tempfile import TemporaryDirectory
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parent))
from tick_tables import ISAS, table
from hmac_equal import X25519_ADD, evidence, source_digest


class X25519AddRegistrationTests(unittest.TestCase):
    def test_receipt_scope_and_native_vector_gate(self):
        root = Path(__file__).resolve().parents[2]
        scope = json.loads((root / "lean/verification-scope.json").read_text())["x25519_add_equal"]
        self.assertEqual(X25519_ADD.claims, {
            target: {"profile": entry["abi"], "theorems": entry["theorems"]}
            for target, entry in scope["targets"].items()
        })
        self.assertEqual(set(X25519_ADD.claims), {
            "linux-arm64", "linux-riscv64", "linux-x86_64", "macos-arm64",
            "macos-x86_64", "windows-arm64", "windows-x86_64",
            "linux-arm64-sha", "linux-x86_64-sha", "macos-arm64-sha",
            "macos-x86_64-sha", "windows-arm64-sha", "windows-x86_64-sha",
        })
        claims = {target: set(claim["theorems"]) for target, claim in X25519_ADD.claims.items()}
        self.assertTrue(all(functions == {"crypto_x25519_add"} for functions in claims.values()))
        graph = {"crypto_x25519_add": {"crypto_x25519"}, "crypto_x25519_sub": {"crypto_x25519"}}
        graphs = {isa: graph for isa, _ in ISAS}
        roles = {"crypto_x25519": "L2"}
        with TemporaryDirectory() as tmp:
            results = Path(tmp)
            for target in claims:
                (results / f"results-{target}.txt").write_text("FUNCTION crypto_x25519 PASS\n")
            add = table("crypto_x25519_add", "L0", results, graphs, roles, x25519_add_claims=claims)
            self.assertIn("| ARM64 | ✅ | ✅ | ✅ | ✅ |", add)
            sub = table("crypto_x25519_sub", "L0", results, graphs, roles, x25519_add_claims=claims)
            self.assertIn("| ARM64 | ✅ | ✅ | ✅ |  |", sub)
            (results / "results-windows-arm64.txt").unlink()
            add = table("crypto_x25519_add", "L0", results, graphs, roles, x25519_add_claims=claims)
            self.assertIn("| ARM64 | ✅ |  | ✅ |  |", add)

    def test_evidence_requires_kernel_replay_and_sail_audit(self):
        with TemporaryDirectory() as tmp:
            output = Path(tmp)
            axioms = output / "x25519-add-axioms.log"
            kernel = output / "x25519-add-kernel.log"
            roots = sorted(X25519_ADD.theorems)
            axiom_lines = "".join(
                f"AXIOMS PASS {name}: [propext, Quot.sound, Classical.choice]\n"
                for name in roots
            )
            axioms.write_text(axiom_lines.replace("Quot.sound", "unexpected"))
            with self.assertRaisesRegex(ValueError, "unapproved set"):
                evidence(output, output, output, X25519_ADD)
            axioms.write_text(axiom_lines)
            kernel.write_text("")
            with self.assertRaisesRegex(ValueError, "fresh kernel replay differs"):
                evidence(output, output, output, X25519_ADD)
            kernel.write_text("".join(f"KERNEL PASS {name}\n" for name in roots))
            with self.assertRaisesRegex(ValueError, "Sail claim audit differs"):
                evidence(output, output, output, X25519_ADD)

    def test_results_normalization_requires_every_documented_table(self):
        root = Path(__file__).resolve().parents[2]
        body = (root / X25519_ADD.documentation).read_text()
        with TemporaryDirectory() as tmp:
            root = Path(tmp)
            doc = root / X25519_ADD.documentation
            doc.parent.mkdir(parents=True)
            doc.write_text(body)
            original = source_digest(root, doc, X25519_ADD)
            doc.write_text(body.replace("| ARM64 |  |  |  |  |", "| ARM64 | ✅ |  |  |  |", 1))
            self.assertEqual(source_digest(root, doc, X25519_ADD), original)
            doc.write_text(body.replace("### `crypto_x25519_sub`", "### `missing`"))
            with self.assertRaisesRegex(ValueError, "unrecognized x25519-add Results content"):
                source_digest(root, doc, X25519_ADD)


if __name__ == "__main__":
    unittest.main()
