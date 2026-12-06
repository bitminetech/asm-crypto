"""Check the fresh and protected-reuse paths for the three legacy SHA-256 claims."""

import hashlib
import json
import os
from pathlib import Path
import sys
import tempfile
import unittest
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parent))
import legacy_sha256_replay as legacy


class LegacyReplayTests(unittest.TestCase):
    def setUp(self):
        scratch = tempfile.TemporaryDirectory()
        self.addCleanup(scratch.cleanup)
        self.root = Path(scratch.name)
        self.build = self.root / "build"
        self.build.mkdir()
        self.origin = {
            "version": 1, "proof": legacy.PROOF, "key": "a" * 64, "commit": "b" * 40, "run_id": 12,
        }
        self.index = {"run_id": 12, "proofs": {legacy.PROOF: self.origin}}
        (self.build / legacy.replay.BASELINE).write_text(json.dumps(self.index))
        identity = patch.object(legacy, "identity", return_value=self.origin["key"])
        identity.start()
        self.addCleanup(identity.stop)
        environment = patch.dict(os.environ, {}, clear=True)
        environment.start()
        self.addCleanup(environment.stop)

    def test_cache_miss_runs_actual_kernel_for_both_audits(self):
        path = self.root / "origin.json"
        (self.build / legacy.replay.BASELINE).unlink()
        legacy.probe(self.root, path)
        self.assertFalse(path.exists())
        with patch.object(legacy.subprocess, "run") as run:
            for module in legacy.GATES:
                legacy.run(self.root, module)
        self.assertEqual([call.args[0][3:] for call in run.call_args_list],
                         [[module, path] for module, path in legacy.GATES.items()])

    def test_matching_origin_reuses_both_kernel_checks(self):
        path = self.root / "origin.json"
        legacy.probe(self.root, path)
        with patch.dict(os.environ, {legacy.ORIGIN: str(path)}), patch.object(legacy.subprocess, "run") as run:
            for module in legacy.GATES:
                legacy.run(self.root, module)
            self.assertEqual(legacy.replay_status(self.root), {
                "kernel_replay": legacy.REUSED, "replay_origin": self.origin,
            })
        run.assert_not_called()

    def test_protected_index_takes_precedence_over_candidate_index(self):
        protected = self.root / "protected.json"
        protected.write_text(json.dumps({"run_id": 14, "proofs": {}}))
        reused = {"kernel_replay": legacy.REUSED, "replay_origin": self.origin}
        with patch.dict(os.environ, {"VERIFIED_REPLAY_INDEX": str(protected)}):
            with self.assertRaisesRegex(ValueError, "origin did not validate"):
                legacy.replay_fields(self.root, reused, self.build)

    def test_cannot_report_reused_origin_as_fresh(self):
        with self.assertRaisesRegex(ValueError, "fresh kernel replay"):
            legacy.replay_fields(self.root, {
                "kernel_replay": legacy.FRESH, "replay_origin": self.origin,
            }, self.build)

    def test_current_vector_content_must_match_the_bound_hash(self):
        from test_reference_vectors import OFFICIAL, check_official

        vector = self.root / "fixture.bin"
        vector.write_bytes(b"known vector content")
        expected = hashlib.sha256(vector.read_bytes()).hexdigest()
        with patch.dict(OFFICIAL, {vector.name: expected}, clear=True):
            check_official(self.root)
            vector.write_bytes(b"changed vector content")
            with self.assertRaisesRegex(ValueError, "coverage/content differs"):
                check_official(self.root)

    def test_issuance_requires_all_three_independently_checked_receipts(self):
        checked = self.root / "checked"
        checked.mkdir()
        output = self.root / "protected" / "legacy-sha256.json"
        receipt = {
            "checked": True, "git_commit": self.origin["commit"], "function": "crypto_sha256",
            "statement_comparison": "passed", "supporting_checks": "passed",
            "kernel_replay": legacy.FRESH,
        }
        with patch.object(legacy.subprocess, "check_output", return_value=self.origin["commit"]):
            for filename, (isa, theorem) in legacy.RECEIPTS.items():
                with self.assertRaises(FileNotFoundError):
                    legacy.issue(self.root, checked, output)
                self.assertFalse(output.exists())
                (checked / filename).write_text(json.dumps(dict(receipt, isa=isa, theorem=theorem)))
            legacy.issue(self.root, checked, output)
        self.assertEqual(json.loads(output.read_bytes()), {
            "version": 1, "proof": legacy.PROOF, "key": self.origin["key"], "commit": self.origin["commit"],
        })


if __name__ == "__main__":
    unittest.main()
