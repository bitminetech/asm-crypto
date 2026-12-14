#!/usr/bin/env python3
"""Regressions for the protected Lean proof reuse boundary."""

from pathlib import Path
from io import BytesIO
import json
import re
import subprocess
import sys
import tempfile
import unittest
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parent))
import proof_replay_evidence as evidence
import check_arm64_equal_bootstrap as bootstrap
from proof_replay_inputs import GITLINKS, TOOLCHAIN_FILES, Ineligible, imports, source_identity
import replay_audited_proofs
import reuse_lean_models


class SharedSetup(unittest.TestCase):
    def test_producer_tracks_shared_commands(self):
        shared = ("  setup:\n    steps:\n      - &install\n        name: Install\n"
                  "        run: |\n          check pinned\n")
        job = "  example-proofs:\n    steps:\n      - *install\n"
        expanded = evidence.expand_setup_steps(shared + job)
        self.assertTrue(expanded.endswith(job.replace("*install", "name: Install\n        run: |\n          check pinned")))
        changed = evidence.expand_setup_steps(shared.replace("pinned", "different") + job)
        self.assertNotEqual(expanded.split("  example-proofs:")[1], changed.split("  example-proofs:")[1])
        for malformed in (job, shared + shared + job, shared + job.rstrip() + " # unsupported\n"):
            with self.assertRaises(Ineligible):
                evidence.expand_setup_steps(malformed)

    def test_ci_size_and_shared_steps(self):
        path = Path(__file__).resolve().parents[2] / ".github/workflows/ci.yml"
        self.assertLessEqual(path.stat().st_size, 500_000)
        expanded = evidence.expand_setup_steps(path.read_text())
        self.assertNotRegex(expanded, r"(?m)^      - [*&]")


class InputIdentity(unittest.TestCase):
    def setUp(self):
        directory = tempfile.TemporaryDirectory(prefix="proof-replay-inputs-")
        self.addCleanup(directory.cleanup)
        self.root = Path(directory.name).resolve()
        self.git("init", "-q")
        for path in GITLINKS:
            self.git("update-index", "--add", "--cacheinfo", "160000," + "a" * 40 + "," + path)
        self.git("-c", "user.name=CI", "-c", "user.email=ci@example.com", "commit", "-qm", "Pin imports")
        for path in TOOLCHAIN_FILES:
            self.write(path, "test pin\n")
        self.write("lean/Proofs/Example.lean", "import Proofs.Callee\n\ntheorem equal : True := trivial\n")
        self.write("lean/Proofs/Callee.lean", "import Mathlib.Data.Nat.Basic\n\ndef callee := 1\n")
        self.write("audit.lean", "import Proofs.Example\nimport Proofs.Callee\n\nrun_cmd pure ()\n")

    def git(self, *args):
        subprocess.run(["git", "-C", self.root, *args], check=True)

    def write(self, relative, content):
        file = self.root / relative
        file.parent.mkdir(parents=True, exist_ok=True)
        file.write_text(content)

    def identity(self):
        return source_identity(self.root, ("Proofs.Example",), ("audit.lean",))

    def test_unrelated_source_has_no_effect(self):
        before = self.identity()
        self.write("lean/Proofs/Unrelated.lean", "def other := 8\n")
        self.assertEqual(self.identity(), before)

    def test_transitive_source_or_toolchain_change_invalidates(self):
        before = self.identity()
        self.write("lean/Proofs/Callee.lean", "def callee := 2\n")
        after = self.identity()
        self.assertNotEqual(after, before)
        self.write("lean-toolchain", "new toolchain\n")
        self.assertNotEqual(self.identity(), after)

    def test_model_archive_identity_ignores_proof_changes_and_pins_imports(self):
        self.git("add", "lean-toolchain")
        self.git("-c", "user.name=CI", "-c", "user.email=ci@example.com", "commit", "-qm", "Pin Lean")
        original = reuse_lean_models.identity(self.root, "HEAD")
        self.git("add", "lean/Proofs/Example.lean")
        self.git("-c", "user.name=CI", "-c", "user.email=ci@example.com", "commit", "-qm", "Change proof")
        self.assertEqual(reuse_lean_models.identity(self.root, "HEAD"), original)
        self.write("lean-toolchain", "new toolchain\n")
        self.git("add", "lean-toolchain")
        self.git("-c", "user.name=CI", "-c", "user.email=ci@example.com", "commit", "-qm", "Update Lean")
        self.assertNotEqual(reuse_lean_models.identity(self.root, "HEAD"), original)

    def test_direct_audit_input_is_bound(self):
        before = self.identity()
        self.write("audit.lean", "import Proofs.Example\n\nrun_cmd pure ()\n")
        self.assertNotEqual(self.identity(), before)

    def test_changes_to_reference_vector_bytes_invalidate_the_job_key(self):
        self.write("lean/verification-scope.json", '{"standard": {"commit": "pin"}}')
        self.write(".github/workflows/ci.yml", "jobs:\n  example-proofs:\n    runs-on: ubuntu-24.04\n")
        self.write("tests/runner/check_example_supporting_proofs.sh", "#!/bin/sh\n")
        with patch.dict(evidence.RECIPES, {"example": ("Proofs.Example", "audit.lean")}), \
             patch.dict(evidence.VECTOR_FILES, {"example": ("sample.bin",)}):
            def key():
                return evidence.key(self.root, self.root, "example", "import Proofs.Example\n", "requirements", {})
            with self.assertRaises(Ineligible):
                key()
            self.write(evidence.VECTOR_HASHES, '{"sample.bin": "' + "a" * 64 + '"}')
            before = key()
            self.write(evidence.VECTOR_HASHES, '{"sample.bin": "' + "b" * 64 + '"}')
            self.assertNotEqual(key(), before)

    def test_unknown_import_or_ambiguous_source_fails_closed(self):
        self.write("lean/Proofs/Callee.lean", "import Unknown.Callee\n")
        with self.assertRaises(Ineligible):
            self.identity()
        self.write("lean/Imports/ethlib/Proofs/Callee.lean", "def other := 1\n")
        with self.assertRaisesRegex(Ineligible, "ambiguous"):
            self.identity()

    def test_imports_handle_comments_and_reject_unhandled_headers(self):
        self.assertEqual(list(imports("module\n/- nested /- note -/ -/\n"
                                      "public meta import Proofs.Example -- comment\n"
                                      "noncomputable section\n")), ["Proofs.Example"])
        with self.assertRaises(Ineligible):
            list(imports("import\nProofs.Example\n"))


class ReplayProvenance(unittest.TestCase):
    repository = "org/asm-crypto"
    workflow = {"id": 123, "path": ".github/workflows/arm64-equal-pin.yml"}
    record = {"version": 1, "proof": "bls-fp6-mul", "run_id": 97, "commit": "b" * 40, "key": "c" * 64}

    def run_data(self, **updates):
        repository = {"id": 51, "full_name": self.repository}
        return {"workflow_id": 123, "path": self.workflow["path"], "event": "workflow_run",
                "status": "completed", "conclusion": "success", "head_branch": "main",
                "repository": repository, "head_repository": repository, **updates}

    def authenticate(self, run, artifact):
        index = {"run_id": 97, "proofs": {self.record["proof"]: self.record}}
        with patch.object(evidence, "context", return_value=(self.repository, 51, "main")), \
             patch.object(evidence, "github_api", side_effect=(self.workflow, run)), \
             patch.object(evidence, "downloaded_index", return_value=artifact):
            return evidence.verify_index(index)

    def test_accepts_only_matching_protected_artifact(self):
        index = {"run_id": 97, "proofs": {self.record["proof"]: self.record}}
        trusted = self.authenticate(self.run_data(), index)
        evidence.verify(self.record, self.record["proof"], self.record["key"], trusted)
        with self.assertRaisesRegex(ValueError, "index differs"):
            self.authenticate(self.run_data(), {**index, "proofs": {}})
        with self.assertRaisesRegex(ValueError, "record differs"):
            evidence.verify({**self.record, "commit": "d" * 40}, self.record["proof"], self.record["key"], trusted)

    def test_rejects_other_workflows_branches_and_failed_runs(self):
        for run in (self.run_data(workflow_id=124), self.run_data(head_branch="feature"),
                    self.run_data(event="pull_request"), self.run_data(conclusion="failure")):
            with self.subTest(run=run), self.assertRaisesRegex(ValueError, "protected verifier"):
                self.authenticate(run, {})

    def test_scoped_record_requires_the_same_approved_contract_and_proof_inputs(self):
        record = {**self.record, "scope_key": "f" * 64}
        index = {"run_id": 97, "proofs": {record["proof"]: record}}
        identity = "b" * 64
        self.assertIsNone(evidence.lookup(index, record["proof"], identity))
        self.assertIsNone(evidence.lookup(index, record["proof"], identity, "e" * 64))
        evidence.verify(record, record["proof"], identity, index, record["scope_key"])

    def test_navigation_scope_matches_only_the_same_version_and_identity(self):
        record = {**self.record, "scope_key": "e" * 64, "scope_key_v2": "f" * 64}
        index = {"run_id": 97, "proofs": {record["proof"]: record}}
        identity = "b" * 64
        self.assertIsNone(evidence.lookup(index, record["proof"], identity, record["scope_key_v2"]))
        self.assertIsNone(evidence.lookup(index, record["proof"], identity, scope_v2=record["scope_key"]))
        evidence.verify(record, record["proof"], identity, index, scope_v2=record["scope_key_v2"])

    def test_partial_index_keeps_missing_checks_from_previous_protected_run(self):
        latest = {"run_id": 98, "proofs": {self.record["proof"]: {**self.record, "run_id": 98}}}
        inherited = {**self.record, "proof": "kzg-domain"}
        previous = {"run_id": 97, "proofs": {self.record["proof"]: self.record, "kzg-domain": inherited}}
        merged = evidence.include_previous(latest, previous)
        self.assertEqual(merged["proofs"][self.record["proof"]]["run_id"], 98)
        self.assertEqual(merged["proofs"]["kzg-domain"], inherited)
        with patch.object(evidence, "context", return_value=(self.repository, 51, "main")), \
             patch.object(evidence, "github_api", side_effect=(self.workflow, self.run_data(), self.run_data())), \
             patch.object(evidence, "downloaded_index", side_effect=(latest, previous)):
            self.assertEqual(evidence.verify_index(merged), merged)
        with patch.object(evidence, "context", return_value=(self.repository, 51, "main")), \
             patch.object(evidence, "github_api", side_effect=(
                 self.workflow, self.run_data(), self.run_data(head_branch="feature"))), \
             patch.object(evidence, "downloaded_index", return_value=latest):
            with self.assertRaisesRegex(ValueError, "protected verifier"):
                evidence.verify_index(merged)

    def test_model_archive_uses_primary_index_with_previous_receipts(self):
        current = "a" * 40
        older = "b" * 40
        latest = {"run_id": 98, "proofs": {"bls-g1-add": {"commit": current, "run_id": 98}}}
        previous = {"run_id": 97, "proofs": {"kzg-domain": {"commit": older, "run_id": 97}}}
        index = evidence.include_previous(latest, previous)
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            with (patch.object(evidence, "context", return_value=(self.repository, 51, "main")),
                  patch.object(evidence, "select_index", return_value=index),
                  patch.object(reuse_lean_models, "git", return_value=current.encode()),
                  patch.object(reuse_lean_models, "identity", return_value="c" * 64),
                  patch.object(reuse_lean_models, "producer_run", return_value=None) as producer):
                reuse_lean_models.seed(root, root / "models")
            producer.assert_called_once_with(self.repository, current, "main")

    def test_model_archive_selection_requires_successful_default_branch_producer(self):
        workflow = {"id": 200, "path": ".github/workflows/ci.yml"}
        commit = "a" * 40
        wrong = self.run_data(id=20, workflow_id=200, path=workflow["path"], event="push",
                              head_branch="feature", head_sha=commit)
        valid = {**wrong, "id": 30, "head_branch": "main"}
        replies = [workflow, {"workflow_runs": [wrong, valid]},
                   {"artifacts": [{"name": "lean-dependencies", "expired": False}]}]
        with patch.object(evidence, "github_api", side_effect=replies):
            self.assertEqual(reuse_lean_models.producer_run(self.repository, commit, "main"), 30)

    def test_partial_recovery_requires_a_completed_default_branch_push(self):
        workflow = {"id": 200, "path": ".github/workflows/ci.yml"}
        commit = "a" * 40
        run = self.run_data(id=30, workflow_id=200, path=workflow["path"], event="push",
                            head_sha=commit, conclusion="failure")
        self.assertEqual(bootstrap.validate_ci_run(run, workflow, self.repository, commit,
                                                  partial_branch="main"), (commit, 30))
        with self.assertRaises(ValueError):
            bootstrap.validate_ci_run(run, workflow, self.repository, commit)
        for update in ({"head_branch": "feature"}, {"event": "pull_request"}, {"status": "in_progress"}):
            with self.subTest(update=update), self.assertRaises(ValueError):
                bootstrap.validate_ci_run({**run, **update}, workflow, self.repository, commit, partial_branch="main")

    def test_partial_results_are_limited_to_successful_jobs(self):
        jobs = [{"name": "build", "status": "completed", "conclusion": "success"},
                {"name": "failed-proofs", "status": "completed", "conclusion": "failure"},
                {"name": "active-proofs", "status": "in_progress", "conclusion": None}]
        with patch.object(bootstrap.subprocess, "check_output",
                          return_value="\n".join(map(json.dumps, jobs))) as api:
            self.assertEqual(bootstrap.successful_ci_jobs(self.repository, 30), {"build"})
        self.assertIn("--paginate", api.call_args.args[0])
        self.assertIn(f"repos/{self.repository}/actions/runs/30/jobs?filter=latest&per_page=20",
                      api.call_args.args[0])

    def test_partial_model_archive_requires_its_build_job_to_have_passed(self):
        workflow = {"id": 200, "path": ".github/workflows/ci.yml"}
        commit = "a" * 40
        run = self.run_data(id=30, workflow_id=200, path=workflow["path"], event="push",
                            head_sha=commit, conclusion="failure")
        for successful, expected in (({"build"}, None), ({"lean-dependencies"}, 30)):
            replies = [workflow, {"workflow_runs": [run]},
                       {"artifacts": [{"name": "lean-dependencies", "expired": False}]}]
            with patch.object(evidence, "github_api", side_effect=replies), \
                 patch.object(reuse_lean_models, "successful_ci_jobs", return_value=successful):
                self.assertEqual(reuse_lean_models.producer_run(self.repository, commit, "main"), expected)


class ReplayCommand(unittest.TestCase):
    def test_vector_command_runs_in_isolated_python(self):
        script = Path(evidence.__file__).resolve()
        with tempfile.TemporaryDirectory(prefix="replay-vector-command-") as directory:
            root = Path(directory)
            expected = {}
            for files in evidence.VECTOR_FILES.values():
                for name in files:
                    data = name.encode()
                    (root / name).write_bytes(data)
                    expected[name] = evidence.sha(data)
            output = root / "hashes.json"
            subprocess.run([sys.executable, "-I", script, "vectors", root, output], check=True)
            self.assertEqual(output.read_bytes(), evidence.canonical(expected))


class ReplaySelection(unittest.TestCase):
    def test_every_workflow_selector_is_registered(self):
        root = Path(__file__).resolve().parents[2]
        workflow = (root / ".github/workflows/ci.yml").read_text()
        command = [sys.executable, "-I", str(root / "tests/runner/hmac_equal.py"), "--help"]
        accepted = set(re.findall(r"--[a-z0-9][a-z0-9-]*", subprocess.check_output(command, text=True)))
        groups = re.findall(r"(?m)^ +proofs: (.+)$", workflow)
        self.assertTrue(groups)
        for group in groups:
            self.assertLessEqual(set(group.split()), accepted)


class ContractIdentity(unittest.TestCase):
    def test_unrelated_function_changes_do_not_change_the_contract_slice(self):
        document = ("# Example\n\n## Spec\nShared requirements\n\n"
                    "## Contents\nSee `crypto_unrelated`.\n\n"
                    "## Function `crypto_wrapper`\nCalls `crypto_leaf`.\n\n"
                    "## Function `crypto_leaf`\nLeaf requirement\n\n"
                    "## Function `crypto_unrelated`\nUnrelated requirement\n\n"
                    "## Type `Example`\nUsed by `crypto_unrelated`.\n\n"
                    "## Results\nGenerated table\n")
        def key(text):
            return evidence.requirement_sections(text, ("crypto_wrapper",))
        original = key(document)
        self.assertIsNotNone(original)
        self.assertEqual(key(document.replace("Unrelated requirement", "New requirement")), original)
        self.assertEqual(key(document.replace("Generated table", "Updated table")), original)
        self.assertNotEqual(key(document.replace("Leaf requirement", "New leaf requirement")), original)
        self.assertNotEqual(key(document.replace("Shared requirements", "New shared requirements")), original)
        self.assertNotEqual(key(document.replace("Used by", "Aligned for")), original)
        shared_requires_unrelated = document.replace("Shared requirements", "See `crypto_unrelated`")
        self.assertNotEqual(key(shared_requires_unrelated),
                            key(shared_requires_unrelated.replace("Unrelated requirement", "New requirement")))
        self.assertIsNone(key(document.replace("## Function `crypto_wrapper`", "## Undeclared Function")))

    def test_navigation_scope_excludes_only_declared_unrelated_function_links(self):
        document = ("# Example\n\n## Contents\n\n### Functions\n\n"
                    "- [`crypto_wrapper`](#function-crypto_wrapper): runs the wrapper.\n"
                    "- [`crypto_leaf`](#function-crypto_leaf): runs the leaf.\n"
                    "Use only caller-provided memory.\n\n"
                    "## Function `crypto_wrapper`\nCalls `crypto_leaf`.\n\n"
                    "## Function `crypto_leaf`\nLeaf requirement.\n\n")
        unrelated = ("- [`crypto_unrelated`](#function-crypto_unrelated): runs the unrelated function.\n")
        expanded = document.replace("Use only", unrelated + "Use only")
        expanded += "## Function `crypto_unrelated`\nUnrelated requirement.\n"

        def key(text, **options):
            return evidence.requirement_sections(text, ("crypto_wrapper",), **options)

        def scoped(text):
            return key(text, include_unrelated_contents=False)

        self.assertNotEqual(key(document), key(expanded))
        self.assertEqual(scoped(document), scoped(expanded))
        self.assertNotEqual(scoped(document), scoped(document.replace("runs the leaf", "changes the leaf")))
        self.assertNotEqual(scoped(document), scoped(document.replace("caller-provided", "shared")))
        self.assertNotEqual(scoped(document), scoped(expanded.replace("#function-crypto_unrelated", "#other")))
        self.assertNotEqual(scoped(document), scoped(document.replace("Use only", unrelated + "Use only")))


class ReplayGrouping(unittest.TestCase):
    def test_scoped_replay_assigns_every_claim_once(self):
        with tempfile.TemporaryDirectory(prefix="replay-audit-group-") as directory:
            audit = Path(directory) / "audit.log"
            audit.write_text("AXIOMS PASS Example.ARM64.equal: []\nAXIOMS PASS Example.RISCV64.equal: []\n")
            args = ["replay", "Proofs.Example", str(audit), "--isa-module", "ARM64", "Proofs.ARM",
                    "--isa-module", "RISCV64", "Proofs.RV"]
            def replay(cmd, *, check, stdout, stderr):
                self.assertTrue(check)
                self.assertEqual(stdout, subprocess.PIPE)
                self.assertEqual(stderr, subprocess.STDOUT)
                return subprocess.CompletedProcess(cmd, 0, stdout=f"{cmd[-1]}\n".encode())

            with (patch.object(sys, "argv", args), patch.dict("os.environ", ASM_CRYPTO_REPLAY_JOBS="2"),
                  patch("subprocess.run", side_effect=replay) as run, patch.object(sys, "stdout") as output):
                output.buffer = BytesIO()
                replay_audited_proofs.main()
                self.assertCountEqual([call.args[0][-2:] for call in run.call_args_list],
                                      [["Proofs.ARM", "Example.ARM64.equal"], ["Proofs.RV", "Example.RISCV64.equal"]])
                self.assertEqual(output.buffer.getvalue(), b"Example.ARM64.equal\nExample.RISCV64.equal\n")
            with patch.object(sys, "argv", args[:-3]), patch("subprocess.run") as run, self.assertRaises(SystemExit):
                replay_audited_proofs.main()
            run.assert_not_called()


if __name__ == "__main__":
    unittest.main()
