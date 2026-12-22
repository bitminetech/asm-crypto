"""Reject stale, weakened and incomplete KZG proof registrations."""

import copy
import json
from pathlib import Path
import sys
import tempfile
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parent))
import hmac_equal as runner
from kzg_batch_evidence import FAMILIES, check_logs


class BlobBatchRegistration(unittest.TestCase):
    proof = runner.KZG_VERIFY_BLOB_KZG_PROOF_BATCH

    def test_identity(self):
        proof = self.proof
        proof.check_scope(runner.ROOT)
        self.assertIs(runner.MODULAR_PROOFS[proof.name], proof)
        self.assertEqual(len(proof.claims), 13)
        self.assertEqual(len(proof.theorems), 4)
        self.assertEqual(proof.functions, ("crypto_" + proof.name.replace("-", "_"),))
        runner.source_digest(runner.ROOT, runner.ROOT / proof.documentation, proof)
        statement = runner.expected_statement(proof)
        self.assertIn("EthLib.Cryptography.Kzg." + FAMILIES[proof.stem][0], statement)
        self.assertIn(f"import Proofs.{proof.stem}Equal", statement)
        for target, claim in proof.claims.items():
            name = claim["theorems"][proof.functions[0]]
            self.assertEqual(".ADX." in name, "x86_64-sha" in target)

    def test_pinned_receipt_path(self):
        family = self.proof.name
        prefix = family.upper().replace("-", "_")
        workflows = runner.ROOT / ".github/workflows"
        ci = (workflows / "ci.yml").read_text()
        trusted = (workflows / "arm64-equal-pin.yml").read_text()
        needs, = (row for row in ci.splitlines() if "needs: [supporting-proofs," in row)
        shared = FAMILIES[self.proof.stem][2] != "blob"
        job_name = "kzg-cell-wrappers" if shared else family
        self.assertEqual(needs.count(job_name + "-proofs"), 1)
        job = ci.split(f"  {job_name}-proofs:\n", 1)[1].split("\n\n", 1)[0]
        self.assertNotIn("select-lean-replay", job)
        script = "check_kzg_cell_wrappers_equal.sh" if shared else "check_kzg_verify_blob_kzg_proof_batch_supporting_proofs.sh"
        self.assertIn(script, job)
        if shared:
            source = (runner.ROOT / "tests/runner" / script).read_text()
            self.assertEqual(source.count("lake env leanchecker --fresh "), 1)
            self.assertIn("ulimit -s unlimited", source)
            umbrella = (runner.ROOT / "lean/Proofs/KzgCellBatchAll.lean").read_text()
            for arch in ("ARM", "X86", "RISCV"):
                self.assertIn(f"import Proofs.{self.proof.stem}.{arch}Equal", umbrella)
            self.assertNotIn("KzgVerifyBlobKzgProofBatch", umbrella)
        self.assertIn(f"hmac_equal.py check --{family} ", job)
        self.assertIn(f"{prefix}_EXPECTED_MANIFEST_SHA256", job)
        self.assertIn(f"--modular-equal-receipt {family} proof-downloads/{job_name}-proof-checks/"
                      f"checked-equal-{family}.json", ci)
        self.assertEqual(trusted.count(f"hmac_equal.py verify --{family} "), 1)
        self.assertEqual(trusted.count(f"name: {family}-equal-checked"), 1)
        self.assertIn(f"{prefix}_EXPECTED_MANIFEST_SHA256", trusted)

    def test_scope(self):
        original = json.loads((runner.ROOT / "lean/verification-scope.json").read_text())
        key = self.proof.name.replace("-", "_") + "_equal"
        record = original[key]
        with tempfile.TemporaryDirectory() as path:
            root = Path(path)
            (root / "lean").mkdir()

            def rejects(label, mutate):
                with self.subTest(label=label):
                    altered = copy.deepcopy(record)
                    mutate(altered)
                    data = {key: altered, "standard": original["standard"], "reference": original["reference"]}
                    (root / "lean/verification-scope.json").write_text(json.dumps(data))
                    with self.assertRaises(ValueError):
                        self.proof.check_scope(root)

            rejects("missing accelerated profile", lambda r: r["targets"].pop("windows-x86_64-sha"))
            rejects("wrong suffix", lambda r: r["targets"]["linux-riscv64"].update(compressed_return_fetch_suffix_hex="3571"))
            rejects("wrong bound", lambda r: r["targets"]["linux-arm64"].update(step_bound=0))
            rejects("wrong stack", lambda r: r["targets"]["linux-x86_64"].update(stack_bytes=3848))
            rejects("wrong entry", lambda r: r["targets"]["macos-arm64"].update(entries=[]))
            rejects("wrong theorem", lambda r: r["targets"]["linux-x86_64-sha"].update(theorems={}))
            rejects("wrong module", lambda r: r["targets"]["windows-arm64"].update(statement_modules={}))
            rejects("wrong reference", lambda r: r["reference"].update(ethlib_commit="0"*40))
            rejects("missing call", lambda r: r["callees"].pop())
            rejects("missing binding", lambda r: r.update(runtime_binding=""))

    def test_no_reused_replays(self):
        with self.assertRaisesRegex(ValueError, "fresh"):
            runner.validate_receipt(runner.ROOT, None, {"schema": 1, "checked": True, "replay_origin": {}}, self.proof)

    def test_incomplete_audit(self):
        rv, = (name for name in self.proof.theorems if ".RISCV64." in name)
        with self.assertRaisesRegex(ValueError, "Sail"):
            check_logs(None, self.proof, [])
        with self.assertRaisesRegex(ValueError, "missing theorem"):
            check_logs(None, self.proof, [f"SAIL CLAIM PASS {rv}"])
        with self.assertRaisesRegex(ValueError, "axiom set"):
            check_logs(None, self.proof, [f"SAIL CLAIM PASS {rv}", f"AXIOMS PASS {rv}: [unknown]"])


class CellBatchRegistration(BlobBatchRegistration):
    proof = runner.KZG_VERIFY_CELL_KZG_PROOF_BATCH


class RecoveryRegistration(BlobBatchRegistration):
    proof = runner.KZG_RECOVER_CELLS_AND_KZG_PROOFS


if __name__ == "__main__":
    unittest.main()
