"""Check registration and isolation of output-first Fp2 receipts."""
import json
from pathlib import Path
import sys
import unittest
from tempfile import TemporaryDirectory

sys.path.insert(0, str(Path(__file__).resolve().parent))
import hmac_equal as equal
from tick_tables import table
from check_bls_fp2_compat_addresses import address_rows


class CompatibilityTests(unittest.TestCase):
    def test_address_table_requires_all_four_entries(self):
        source = (equal.ROOT / "tests/runner/runner.c").read_text()
        rows = address_rows(source)
        self.assertEqual(len(rows), 4)
        for row in rows:
            with self.subTest(entry=row[0]):
                with self.assertRaises(ValueError):
                    address_rows(source.replace(row[0], "missing"))
                with self.assertRaises(ValueError):
                    address_rows(source.replace(row[0], next(x[0] for x in rows if x != row)))

    def test_contracts(self):
        scope = json.loads((equal.ROOT / "lean/verification-scope.json").read_text())
        proofs = [p for p in vars(equal).values() if isinstance(p, equal.Fp2CompatProof)]
        self.assertEqual({p.functions[0] for p in proofs},
                         {row[0] for row in address_rows((equal.ROOT / "tests/runner/runner.c").read_text())})
        for proof in proofs:
            with self.subTest(proof=proof.name):
                proof.check_scope(equal.ROOT)
                leaf, = proof.functions
                key = leaf.removeprefix("crypto_")
                entry = scope[key + "_equal"]
                self.assertEqual(len(proof.claims), 13)
                self.assertEqual(len(proof.theorems), 4 if proof is equal.BLS_FP2_NEG_LEGACY else 3)
                self.assertEqual(proof.claims, {
                    target: {"profile": row["abi"], "theorems": row["theorems"]}
                    for target, row in entry["targets"].items()
                })
                for row in entry["targets"].values():
                    self.assertEqual(row["entries"], [leaf])
                    self.assertTrue((equal.ROOT / row["statement_modules"][leaf]).is_file())
                standard = getattr(equal, key.removesuffix("_compat").removesuffix("_legacy").upper())
                self.assertTrue(standard.theorems.isdisjoint(proof.theorems))
                self.assertIn("sailTransfer.specification.requirements", equal.expected_statement(proof))
                equal.source_digest(equal.ROOT, equal.ROOT / proof.documentation, proof)
                for workflow, action in (("ci", "check"), ("arm64-equal-pin", "verify")):
                    text = (equal.ROOT / f".github/workflows/{workflow}.yml").read_text()
                    self.assertIn(f"hmac_equal.py {action} --{proof.name} ", text)
                    self.assertIn("vars." + entry["expected_manifest_sha256_variable"], text)

    def test_registration_rejects_wrong_reference_and_statement(self):
        for proof in (equal.BLS_FP2_ADD_COMPAT, equal.BLS_FP2_SUB_COMPAT,
                      equal.BLS_FP2_MUL_NR_COMPAT, equal.BLS_FP2_NEG_LEGACY):
            key = proof.functions[0].removeprefix("crypto_") + "_equal"
            original = json.loads((equal.ROOT / "lean/verification-scope.json").read_text())[key]
            with TemporaryDirectory() as tmp:
                root = Path(tmp)
                path = root / "lean/verification-scope.json"
                path.parent.mkdir()
                for field in ("expected_statement", "reference", "image"):
                    replacement = {"ethlib_adapter": "other"} if field == "reference" else "other"
                    path.write_text(json.dumps({key: {**original, field: replacement}}))
                    with self.subTest(proof=proof.name, field=field), self.assertRaises(ValueError):
                        proof.check_scope(root)

    def test_receipt_requires_each_replay_and_profile(self):
        proof = equal.BLS_FP2_ADD_COMPAT
        audit = [f"AXIOMS PASS {name}: [propext, Classical.choice, Quot.sound]"
                 for name in proof.theorems]
        audit.extend(f"SAIL CLAIM PASS {name}" for name in proof.theorems if ".RISCV64." in name)
        audit.append(f"ETHLIB PASS {proof.ethlib_adapter}: [propext, Classical.choice, Quot.sound]")
        with TemporaryDirectory() as tmp:
            root = Path(tmp)
            (root / f"{proof.name}-statement.log").write_bytes(b"")
            logs = {}
            for isa in ("ARM", "X86", "RISCV"):
                logs[root / f"{proof.name}-{isa}-kernel.log"] = (
                    f"leanchecker --fresh Proofs.{proof.namespace}.{isa}Equal passed\n")
            logs[root / f"{proof.name}-direct.log"] = "".join(
                f"{target}: 15 {proof.functions[0]} ABI vectors passed\n"
                for target in ("linux-x86_64", "linux-x86_64-sha", "linux-arm64",
                               "linux-arm64-sha", "linux-riscv64"))
            for path, text in logs.items():
                path.write_text(text)
            equal.check_fp2_compat_logs(root, proof, audit)
            for path, text in logs.items():
                with self.subTest(log=path.name):
                    path.write_text("".join(text.splitlines(keepends=True)[:-1]))
                    with self.assertRaises(ValueError):
                        equal.check_fp2_compat_logs(root, proof, audit)
                    path.write_text(text)
            for bad in (audit[:-1], audit[:-2] + audit[-1:], audit + audit[-1:],
                        [line.replace(proof.ethlib_adapter, "other") for line in audit],
                        [line.replace("propext", "unapproved") for line in audit]):
                with self.assertRaises(ValueError):
                    equal.check_fp2_compat_logs(root, proof, bad)

    def test_direct_results_required(self):
        with TemporaryDirectory() as tmp:
            root = Path(tmp)
            proof = equal.BLS_FP2_ADD_COMPAT
            leaf, = proof.functions
            graphs = {isa: {} for isa in ("arm64", "x86_64", "riscv64")}
            claims = {t: set(r["theorems"]) for t, r in proof.claims.items()}

            def render():
                return table(leaf, "L0", root, graphs, {}, bls_fp2_add_compat_claims=claims)

            self.assertNotIn("✅", render())
            for target in claims:
                (root / f"results-{target}.txt").write_text(f"FUNCTION {leaf} PASS\n")
            self.assertIn("| ARM64 | ✅ | ✅ | ✅ | ✅ |", render())
            del claims["windows-arm64"]
            self.assertIn("| ARM64 | ✅ | ✅ | ✅ |  |", render())


if __name__ == "__main__":
    unittest.main()
