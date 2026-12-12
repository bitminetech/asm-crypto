#!/usr/bin/env python3
"""Check that the KZG bit reversal receipt authorizes only its native leaf."""

import json
import re
from pathlib import Path
import sys
from tempfile import TemporaryDirectory
import unittest
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parent))
import check_kzg_bit_reversal_linked_images as binder
from hmac_equal import KZG_BIT_REVERSAL, expected_statement, source_digest
from tick_tables import ISAS, table

ROOT = Path(__file__).resolve().parents[2]
LEAF = "crypto_kzg_bit_reversal"
SIBLING = "crypto_kzg_fr_add"
CALLER = "crypto_kzg_recover_cells_and_kzg_proofs"


class KzgBitReversalRegistrationTests(unittest.TestCase):
    def test_riscv_relocations_ignore_duplicate_unreferenced_symbols(self):
        rows = "0010 t .L0\n0012 t .L0\n0104 t .Ltarget\n"
        with patch.object(binder, "relocs_at", return_value=[(0, "R_RISCV_BRANCH", ".Ltarget")]), \
             patch.object(binder.subprocess, "check_output", return_value=rows):
            self.assertEqual(
                binder.resolve_object(Path("bls12381.o"), "riscv64", 0x100,
                                      [bytes.fromhex("63000000"), bytes.fromhex("13000000")],
                                      "llvm-nm", "llvm-objdump", ".text"),
                bytes.fromhex("6302000013000000"),
            )

    def test_riscv_relocations_require_unique_local_instruction_targets(self):
        for rows, error in [
            ("0104 t .Ltarget\n0104 t .Ltarget\n", "duplicate local relocation target"),
            ("0104 T .Ltarget\n", "must be a local code symbol"),
            ("0102 t .Ltarget\n", "relocation must target an instruction"),
            ("0108 t .Ltarget\n", "relocation must target an instruction"),
        ]:
            with self.subTest(rows=rows), \
                 patch.object(binder, "relocs_at", return_value=[(0, "R_RISCV_BRANCH", ".Ltarget")]), \
                 patch.object(binder.subprocess, "check_output", return_value=rows):
                with self.assertRaisesRegex(ValueError, error):
                    binder.resolve_object(Path("bls12381.o"), "riscv64", 0x100,
                                          [bytes.fromhex("63000000"), bytes.fromhex("13000000")],
                                          "llvm-nm", "llvm-objdump", ".text")

    def test_changed_prefix_status_and_exchange_are_rejected(self):
        original = (ROOT / binder.SOURCE).read_text()
        matches = list(re.finditer(r"(  #\[0x)([0-9a-f]{2})", original))
        self.assertGreater(len(matches), 26)
        # ARM64 input load, the first exchange load, and zero-status instruction.
        for index in (0, 15, 24):
            with self.subTest(index=index), TemporaryDirectory() as directory:
                root = Path(directory)
                lean = root / binder.SOURCE
                lean.parent.mkdir(parents=True)
                lean.write_text(original)
                parts = original.split("def ")
                images = {
                    isa: [bytes.fromhex(match.replace("0x", "").replace(",", ""))
                          for match in re.findall(r"#\[([^]]+)\]", part)]
                    for isa, part in zip(binder.LAYOUT, parts[1:4])
                }
                operation = images["arm64"][index]
                images["arm64"][index] = bytes([operation[0] ^ 1]) + operation[1:]
                with patch.object(binder, "verify", return_value=({}, images)):
                    with self.assertRaisesRegex(ValueError, "differ from the checked Lean source"):
                        binder.check(root / "build", "llvm-nm", root)

    def test_riscv_return_fetch_suffix_is_exact(self):
        with patch.object(binder, "elf_executable_bytes", return_value=b"\x01\x00"):
            self.assertEqual(binder.checked_fetch_suffix(Path("runner"), 106, "RV64"), "0100")
        with patch.object(binder, "elf_executable_bytes", return_value=b"\x00\x00"):
            with self.assertRaisesRegex(ValueError, "return fetch suffix differs"):
                binder.checked_fetch_suffix(Path("runner"), 106, "RV64")

    def test_external_pin_revalidates_the_proof_receipt(self):
        pins = (ROOT / ".github/workflows/arm64-equal-pin.yml").read_text()
        self.assertIn("hmac_equal.py verify --kzg-bit-reversal", pins)
        self.assertIn("name: kzg-bit-reversal-equal-checked", pins)

    def test_claim_matches_scope(self):
        scope = json.loads((ROOT / "lean/verification-scope.json").read_text())["kzg_bit_reversal_equal"]
        self.assertEqual(KZG_BIT_REVERSAL.claims, {
            target: {"profile": entry["abi"], "theorems": entry["theorems"]}
            for target, entry in scope["targets"].items()
        })
        self.assertEqual(len(KZG_BIT_REVERSAL.claims), 13)
        for target in scope["targets"].values():
            self.assertEqual(target["entries"], [LEAF])
            self.assertTrue(all((ROOT / path).is_file() for path in target["statement_modules"].values()))
        self.assertNotIn(SIBLING.removeprefix("crypto_"), expected_statement(KZG_BIT_REVERSAL))
        self.assertIn("BorrowedState.Equal", expected_statement(KZG_BIT_REVERSAL))
        self.assertIn("bitReversalPermutation", expected_statement(KZG_BIT_REVERSAL))

    def test_only_the_leaf_with_all_native_results_gets_a_tick(self):
        with TemporaryDirectory() as directory:
            results = Path(directory)
            for target in KZG_BIT_REVERSAL.claims:
                (results / f"results-{target}.txt").write_text(f"FUNCTION {CALLER} PASS\n")
            claims = {target: set(entry["theorems"]) for target, entry in KZG_BIT_REVERSAL.claims.items()}
            graphs = {isa: {LEAF: {CALLER}, SIBLING: {CALLER}} for isa, _ in ISAS}
            roles = {CALLER: "L2"}
            def row(symbol):
                return table(symbol, "L0", results, graphs, roles, kzg_bit_reversal_claims=claims)
            self.assertIn("| ARM64 | ✅ | ✅ | ✅ | ✅ |", row(LEAF))
            self.assertIn("| ARM64 | ✅ | ✅ | ✅ |  |", row(SIBLING))
            (results / "results-windows-arm64.txt").unlink()
            self.assertIn("| ARM64 | ✅ |  | ✅ |  |", row(LEAF))

    def test_workflow_runs_its_own_support_and_validates_its_own_receipt(self):
        workflow = (ROOT / ".github/workflows/ci.yml").read_text()
        section = workflow.split("  kzg-bit-reversal-proofs:\n", 1)[1]
        job = section.split("\n  x25519-add-proofs:", 1)[0]
        self.assertIn("tests/runner/check_kzg_bit_reversal_supporting_proofs.sh", job)
        self.assertNotIn("tests/runner/check_kzg_cell_indices_supporting_proofs.sh", job)
        self.assertIn("tests/runner/hmac_equal.py check --kzg-bit-reversal", job)
        self.assertIn("args+=(--kzg-bit-reversal-equal-receipt "
                      "proof-downloads/kzg-bit-reversal-proof-checks/checked-equal-kzg-bit-reversal.json)", workflow)
        runner = (ROOT / "tests/runner/check_kzg_bit_reversal_supporting_proofs.sh").read_text()
        self.assertIn("replay_audited_proofs.py Proofs.KzgBitReversalEqual", runner)
        self.assertIn("lake env lean tests/runner/lean/KzgBitReversalVectors.lean", runner)
        self.assertIn("tests/runner/hmac_equal.py report --kzg-bit-reversal", runner)

    def test_digest_rejects_incomplete_results_tables(self):
        with TemporaryDirectory() as directory:
            root = Path(directory)
            doc = root / KZG_BIT_REVERSAL.documentation
            doc.parent.mkdir(parents=True)
            text = (ROOT / KZG_BIT_REVERSAL.documentation).read_text()
            doc.write_text(text)
            original = source_digest(root, doc, KZG_BIT_REVERSAL)
            heading = f"### `{LEAF}`"
            doc.write_text(text.replace(heading, "### `missing`"))
            with self.assertRaisesRegex(ValueError, "unrecognized .* Results content"):
                source_digest(root, doc, KZG_BIT_REVERSAL)
            prefix, leaf_table = text.split(heading, 1)
            doc.write_text(prefix + heading + leaf_table.replace("| ARM64 | ✅ | ✅ | ✅ |  |",
                                                                  "| ARM64 | ✅ | ✅ | ✅ | ✅ |", 1))
            self.assertEqual(source_digest(root, doc, KZG_BIT_REVERSAL), original)


if __name__ == "__main__":
    unittest.main()
