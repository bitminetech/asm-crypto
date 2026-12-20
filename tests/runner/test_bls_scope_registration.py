"""Check that BLS scope records select the existing registered proof modules."""
import json
from pathlib import Path
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parent))
import hmac_equal as equal


class ScopeTests(unittest.TestCase):
    def test_ambient_and_image_registrations(self):
        root = equal.ROOT
        scope = json.loads((root / "lean/verification-scope.json").read_text())
        for proof in (equal.BLS_G1_DOUBLE, equal.BLS_G1_MUL, equal.BLS_G1_UNCOMPRESS, equal.BLS_FP_INVERSE):
            function, = proof.functions
            key = function.removeprefix("crypto_")
            with self.subTest(entry=function):
                record = scope[key + "_equal"]
                self.assertEqual(record["proof_id"], "equal")
                self.assertEqual(set(record["targets"]), set(proof.claims))
                self.assertEqual(len(record["targets"]), 13)
                self.assertEqual(record["checked_targets_evidence"], "build/verification/" + proof.receipt)
                module = "Proofs." + proof.module
                self.assertIn("import " + module, equal.expected_statement(proof))
                entry = root / "lean" / (module.replace(".", "/") + ".lean")
                imports = entry.read_text().splitlines()
                for name, row in record["targets"].items():
                    self.assertEqual(row["entries"], [function])
                    self.assertEqual({"profile": row["abi"], "theorems": row["theorems"]}, proof.claims[name])
                    path = Path(row["statement_modules"][function])
                    self.assertTrue((root / path).is_file())
                    self.assertIn("import " + ".".join(path.relative_to("lean").with_suffix("").parts), imports)
                for source in [*record["reference"]["modules"], record["image"],
                               *record.get("additional_images", []), record["artifact_check"]]:
                    self.assertTrue((root / source).is_file(), source)
                for env in ("expected_manifest_variable", "expected_manifest_sha256_variable"):
                    self.assertIn("vars." + record[env], (root / ".github/workflows/ci.yml").read_text())


if __name__ == "__main__":
    unittest.main()
