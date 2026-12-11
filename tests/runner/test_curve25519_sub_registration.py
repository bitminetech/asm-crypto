#!/usr/bin/env python3
"""Check that only the independently pinned subtraction entries receive ticks."""

import json
from pathlib import Path
import sys
from tempfile import TemporaryDirectory
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parent))
from hmac_equal import ED25519_FE_SUB, X25519_SUB, evidence, expected_statement, source_digest
from tick_tables import ISAS, table


REGISTRATIONS = (
    ("x25519_sub_equal", X25519_SUB, "0100", "crypto_x25519", "crypto_x25519_add", "x25519_sub_claims"),
    ("ed25519_fe_sub_equal", ED25519_FE_SUB, "0100", "crypto_ed25519_public_key", "crypto_ed25519_fe_add",
     "ed25519_fe_sub_claims"),
)
ROOT = Path(__file__).resolve().parents[2]


class Curve25519SubRegistrationTests(unittest.TestCase):
    def test_each_claim_has_its_own_linked_symbol_and_finish_bytes(self):
        scope = json.loads((ROOT / "lean/verification-scope.json").read_text())
        for registration, proof, suffix, _, _, _ in REGISTRATIONS:
            with self.subTest(proof=proof.name):
                targets = scope[registration]["targets"]
                self.assertEqual(proof.claims, {
                    target: {"profile": entry["abi"], "theorems": entry["theorems"]}
                    for target, entry in targets.items()
                })
                expected_targets = {
                    "linux-arm64", "linux-riscv64", "linux-x86_64", "macos-arm64",
                    "macos-x86_64", "windows-arm64", "windows-x86_64",
                }
                expected_targets |= {target + "-sha" for target in expected_targets if target != "linux-riscv64"}
                self.assertEqual(set(proof.claims), expected_targets)
                self.assertEqual(targets["linux-riscv64"]["compressed_return_fetch_suffix_hex"], suffix)
                for target in targets.values():
                    self.assertEqual(tuple(target["entries"]), proof.functions)
                    self.assertTrue(all((ROOT / path).is_file() for path in target["statement_modules"].values()))
                other = ED25519_FE_SUB if proof is X25519_SUB else X25519_SUB
                self.assertTrue(proof.theorems.isdisjoint(other.theorems))
                self.assertNotIn(next(iter(other.theorems)), expected_statement(proof))

    def test_receipt_does_not_authorize_siblings_or_missing_targets(self):
        for _, proof, _, caller, sibling, tick_argument in REGISTRATIONS:
            with self.subTest(proof=proof.name), TemporaryDirectory() as directory:
                symbol, = proof.functions
                results = Path(directory)
                for target in proof.claims:
                    (results / f"results-{target}.txt").write_text(f"FUNCTION {caller} PASS\n")
                claims = {target: set(claim["theorems"]) for target, claim in proof.claims.items()}
                graph = {symbol: {caller}, sibling: {caller}}
                graphs = {isa: graph for isa, _ in ISAS}
                roles = {caller: "L2"}
                proof_ticks = {tick_argument: claims}
                self.assertIn("| ARM64 | ✅ | ✅ | ✅ | ✅ |", table(symbol, "L0", results, graphs, roles, **proof_ticks))
                self.assertIn("| ARM64 | ✅ | ✅ | ✅ |  |", table(sibling, "L0", results, graphs, roles, **proof_ticks))
                (results / "results-windows-arm64.txt").unlink()
                self.assertIn("| ARM64 | ✅ |  | ✅ |  |", table(symbol, "L0", results, graphs, roles, **proof_ticks))

    def test_normalizer_requires_all_documented_result_tables(self):
        for _, proof, _, _, _, _ in REGISTRATIONS:
            with self.subTest(proof=proof.name), TemporaryDirectory() as directory:
                root = Path(directory)
                doc = root / proof.documentation
                doc.parent.mkdir(parents=True)
                text = (ROOT / proof.documentation).read_text()
                doc.write_text(text)
                original = source_digest(root, doc, proof)
                heading = f"### `{proof.functions[0]}`"
                doc.write_text(text.replace(heading, "### `missing`"))
                with self.assertRaisesRegex(ValueError, "unrecognized .* Results content"):
                    source_digest(root, doc, proof)
                head, tail = text.split(heading, 1)
                doc.write_text(head + heading + tail.replace("| ARM64 | ✅ | ✅ | ✅ |  |",
                                                             "| ARM64 | ✅ | ✅ | ✅ | ✅ |", 1))
                self.assertEqual(source_digest(root, doc, proof), original)


    def test_x25519_subtraction_requires_fresh_audits(self):
        proof = X25519_SUB
        names = sorted(proof.theorems)
        rv = next(name for name in names if ".RISCV64." in name)
        approved = "propext, Quot.sound, Classical.choice"
        axioms = "".join(f"AXIOMS PASS {name}: [{approved}]\n" for name in names)
        sail = f"SAIL CLAIM PASS {rv}\n"
        header = "Replaying 1 audited declarations and their dependencies in a fresh kernel\n"
        kernel = "".join(f"{header}KERNEL PASS {name}\n" for name in names)
        cases = [
            (axioms, kernel, "Sail claim audit differs"),
            (axioms + sail, None, "x25519-sub-kernel.log"),
            (axioms + sail, kernel.replace(header, ""), "must contain one run for each ISA"),
            (axioms + sail, kernel.replace(f"KERNEL PASS {rv}\n", ""), "fresh kernel replay differs"),
            (axioms.replace(approved, "propext, sorryAx") + sail, kernel, "unapproved set"),
        ]
        with TemporaryDirectory() as directory:
            out = Path(directory)
            kernel_log = out / "x25519-sub-kernel.log"
            for audit, replay, reason in cases:
                with self.subTest(reason=reason):
                    (out / "x25519-sub-axioms.log").write_text(audit)
                    if replay is None:
                        kernel_log.unlink(missing_ok=True)
                        with self.assertRaisesRegex(FileNotFoundError, reason):
                            evidence(ROOT, out, out, proof)
                    else:
                        kernel_log.write_text(replay)
                        with self.assertRaisesRegex(ValueError, reason):
                            evidence(ROOT, out, out, proof)


if __name__ == "__main__":
    unittest.main()
