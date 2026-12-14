import sys
import json
import re
from tempfile import TemporaryDirectory
import unittest
from pathlib import Path
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parent))

from hmac_equal import BLS_G1_ADD, BLS_G1_ADD_AFFINE, BLS_G1_ADD_SELECT, BLS_FP_NEG, expected_statement, source_digest
from proof_replay_evidence import RECIPES


ROOT = Path(__file__).resolve().parents[2]


class BlsG1AddRegistrationTests(unittest.TestCase):
    def test_producer_and_trusted_consumer_require_the_pinned_receipt(self):
        workflow = (ROOT / ".github/workflows/ci.yml").read_text()
        start = workflow.split("  bls-g1-add-proofs:\n", 1)[1]
        job = re.split(r"\n  [\w-]+:\n", start, maxsplit=1)[0]
        refs = [line for line in workflow.splitlines() if "needs: [supporting-proofs," in line]
        self.assertEqual(len(refs), 1)
        self.assertEqual(refs[0].count("bls-g1-add-proofs"), 1)
        self.assertIn("hmac_equal.py check --bls-g1-add", job)
        self.assertIn("BLS_G1_ADD_EXPECTED_MANIFEST_SHA256", job)
        trusted = (ROOT / ".github/workflows/arm64-equal-pin.yml").read_text()
        self.assertIn("hmac_equal.py verify --bls-g1-add", trusted)
        self.assertIn("name: bls-g1-add-equal-checked", trusted)

    def test_only_addition_is_in_scope(self):
        statement = expected_statement(BLS_G1_ADD)
        self.assertEqual(statement.count("bls_g1_add.equal"), 4)
        self.assertEqual(len(BLS_G1_ADD.targets), 7)
        self.assertNotIn(".bls_g1_neg.equal", statement)

    def test_verification_scope_names_each_exact_claim(self):
        scope = json.loads((ROOT / "lean/verification-scope.json").read_text())["bls_g1_add_equal"]
        self.assertEqual(sorted(scope["targets"]), sorted(BLS_G1_ADD.claims))
        for target, entry in scope["targets"].items():
            claim = entry["theorems"]["crypto_bls_g1_add"]
            self.assertIn(claim, expected_statement(BLS_G1_ADD), target)
            self.assertTrue((ROOT / entry["statement_modules"]["crypto_bls_g1_add"]).is_file(), target)

    def test_add_missing_profile_fails_closed(self):
        import check_bls_g1_add_standard_images as images
        from hmac_equal import check_bls_g1_add_artifacts
        complete = {target: {} for target in BLS_G1_ADD.claims}
        self.assertEqual(len(complete), 13)
        with patch.object(images, "check", return_value=complete):
            self.assertEqual(check_bls_g1_add_artifacts(None, None, None), complete)
        for target in complete:
            incomplete = {key: value for key, value in complete.items() if key != target}
            with self.subTest(target=target), patch.object(images, "check", return_value=incomplete):
                with self.assertRaises(ValueError):
                    check_bls_g1_add_artifacts(None, None, None)
        with patch.object(images, "check", return_value=complete | {"linux-riscv64-sha": {}}):
            with self.assertRaises(ValueError):
                check_bls_g1_add_artifacts(None, None, None)

    def test_selector_claim_has_its_own_replay_and_outside_pin(self):
        proof = BLS_G1_ADD_SELECT
        self.assertEqual(proof.functions, ("crypto_bls_g1_add_select",))
        self.assertEqual(len(proof.targets), 7)
        statement = expected_statement(proof)
        self.assertEqual(statement.count(".bls_g1_add_select.equal"), 3)
        self.assertNotIn(".bls_g1_add.equal", statement)

        scope = json.loads((ROOT / "lean/verification-scope.json").read_text())["bls_g1_add_select_equal"]
        self.assertEqual(sorted(scope["targets"]), sorted(proof.claims))
        baseline = {"linux-arm64", "linux-x86_64", "linux-riscv64",
                    "windows-arm64", "windows-x86_64", "macos-arm64", "macos-x86_64"}
        accelerated = {target + "-sha" for target in baseline if target != "linux-riscv64"}
        self.assertEqual(set(proof.claims), baseline | accelerated)
        self.assertNotIn("linux-riscv64-sha", proof.claims)
        for target in proof.targets:
            if target != "linux-riscv64":
                self.assertEqual(proof.claims[target]["theorems"], proof.claims[target + "-sha"]["theorems"])
        for target, entry in scope["targets"].items():
            claim = entry["theorems"]["crypto_bls_g1_add_select"]
            self.assertIn(claim, statement, target)
            self.assertTrue((ROOT / entry["statement_modules"]["crypto_bls_g1_add_select"]).is_file(), target)
        workflow = (ROOT / ".github/workflows/ci.yml").read_text()
        start = workflow.split("  bls-g1-add-select-proofs:\n", 1)[1]
        block = re.split(r"\n  [\w-]+:\n", start, maxsplit=1)[0]
        self.assertIn("BLS_G1_ADD_SELECT_EXPECTED_MANIFEST_SHA256", block)
        self.assertIn("hmac_equal.py check --bls-g1-add-select ", block)
        self.assertIn("Proofs.BlsG1AddSelectEqual", RECIPES["bls-g1-add-select"])

    def test_selector_missing_profile_fails_closed(self):
        import check_bls_g1_add_select_images as images
        from hmac_equal import check_bls_g1_add_select_artifacts
        complete = {target: {} for target in BLS_G1_ADD_SELECT.claims}
        with patch.object(images, "check", return_value=complete):
            self.assertEqual(check_bls_g1_add_select_artifacts(None, None, None), complete)
        for target in complete:
            incomplete = {key: value for key, value in complete.items() if key != target}
            with self.subTest(target=target), patch.object(images, "check", return_value=incomplete):
                with self.assertRaises(ValueError):
                    check_bls_g1_add_select_artifacts(None, None, None)
        extra = complete | {"linux-riscv64-sha": {}}
        with patch.object(images, "check", return_value=extra), self.assertRaises(ValueError):
            check_bls_g1_add_select_artifacts(None, None, None)

    def test_affine_claim_has_its_own_replay_and_outside_pin(self):
        proof = BLS_G1_ADD_AFFINE
        self.assertEqual(proof.functions, ("crypto_bls_g1_add_affine",))
        self.assertEqual(len(proof.targets), 7)
        statement = expected_statement(proof)
        self.assertEqual(statement.count(".bls_g1_add_affine.equal"), 4)
        self.assertEqual(len(proof.claims), 13)
        self.assertIn("G1.add", statement)
        self.assertNotIn(".bls_g1_add.equal", statement)

        scope = json.loads((ROOT / "lean/verification-scope.json").read_text())["bls_g1_add_affine_equal"]
        self.assertEqual(sorted(scope["targets"]), sorted(proof.claims))
        for target, entry in scope["targets"].items():
            claim = entry["theorems"]["crypto_bls_g1_add_affine"]
            self.assertIn(claim, statement, target)
            self.assertTrue((ROOT / entry["statement_modules"]["crypto_bls_g1_add_affine"]).is_file(), target)
        workflow = (ROOT / ".github/workflows/ci.yml").read_text()
        start = workflow.split("  bls-g1-add-affine-proofs:\n", 1)[1]
        block = re.split(r"\n  [\w-]+:\n", start, maxsplit=1)[0]
        self.assertIn("BLS_G1_ADD_AFFINE_EXPECTED_MANIFEST_SHA256", block)
        self.assertIn("hmac_equal.py check --bls-g1-add-affine ", block)
        self.assertIn("Proofs.BlsG1AddAffineEqual", RECIPES["bls-g1-add-affine"])

    def test_selector_results_are_counted_and_generated_ticks_preserve_the_manifest(self):
        document = ROOT / BLS_G1_ADD.documentation
        text = document.read_text(encoding="utf-8")
        requirements, results = text.split("\n## Results\n", 1)
        documented = tuple(re.findall(r"^## Function `([^`]+)`", requirements, re.M))
        import tick_tables as ticks
        graphs = {isa: {} for isa, _ in ticks.ISAS}
        with TemporaryDirectory() as empty:
            generated_tables = [ticks.table(f, "L0", empty, graphs, {}) for f in documented]
        results = "\n" + ticks.MARKER + "\n\n" + "\n\n".join(generated_tables) + "\n"
        generated = tuple(re.findall(r"^### `([^`]+)`", results, re.M))
        self.assertEqual(documented, generated)
        self.assertEqual(generated, BLS_FP_NEG.result_functions)
        self.assertEqual(generated, BLS_G1_ADD.result_functions)
        selector = "crypto_bls_g1_add_select"
        self.assertEqual(generated.count(selector), 1)
        start = results.index("### `crypto_bls_g1_add_select`\n\n")
        published = requirements + "\n## Results\n" + results[:start] + results[start:].replace(
            "| ARM64 |  |  |  |  |", "| ARM64 | ✅ | ✅ | ✅ | ✅ |", 1)
        with TemporaryDirectory() as temporary:
            root = Path(temporary)
            generated_doc = root / BLS_G1_ADD.documentation
            generated_doc.parent.mkdir(parents=True)
            generated_doc.write_text(published, encoding="utf-8")
            self.assertEqual(source_digest(root, generated_doc, BLS_G1_ADD),
                             source_digest(ROOT, document, BLS_G1_ADD))
            generated_doc.write_text(published.replace("### `crypto_bls_fp2_neg_legacy`", "### `unexpected`"))
            with self.assertRaises(ValueError):
                source_digest(root, generated_doc, BLS_G1_ADD)

    def test_combined_producers_trusted_validation_and_results_keep_each_receipt(self):
        workflow = (ROOT / ".github/workflows/ci.yml").read_text()
        trusted = (ROOT / ".github/workflows/arm64-equal-pin.yml").read_text()
        results = next(line for line in workflow.splitlines() if "needs: [supporting-proofs," in line)
        dependencies = results.split("[", 1)[1].split("]", 1)[0].split(", ")
        self.assertEqual(len(dependencies), len(set(dependencies)))
        for proof in ("bls-g1-add", "bls-g1-add-select", "bls-g1-add-affine", "bls-g2-double", "aes128-gcm-ae", "kzg-shift-vals", "kzg-blob-to-poly"):
            flag = "aes-gcm-ae" if proof == "aes128-gcm-ae" else proof
            with self.subTest(proof=proof):
                self.assertEqual(dependencies.count(f"{proof}-proofs"), 1)
                self.assertEqual(workflow.count(f"  {proof}-proofs:\n"), 1)
                self.assertEqual(trusted.count(f"hmac_equal.py verify --{flag} "), 1)
                self.assertEqual(workflow.count(f"--{flag}-equal-receipt "), 1)
                self.assertIn(proof, RECIPES)


if __name__ == "__main__":
    unittest.main()
