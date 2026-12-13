#!/usr/bin/env python3
"""Tick rendering requires a current, complete 13-profile HMAC finish receipt."""

import json
from pathlib import Path
import sys
from tempfile import TemporaryDirectory
import unittest
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parent))

import hmac_finish_equal as finish
import tick_tables as tick


class FinishTickTests(unittest.TestCase):
    def test_pinned_receipt_only_awards_finish_tick_with_all_profiles(self):
        with TemporaryDirectory() as temporary:
            root = Path(temporary)
            reference = root / "hmac.md"
            evidence = root / "receipt.json"
            for system, isa in tick.SUPPORTED:
                (root / f"results-{system}-{isa}.txt").write_text(
                    f"FUNCTION {finish.FUNCTION} PASS\n"
                )

            artifacts = {target: {"image_sha256": finish.digest(target.encode())} for target in finish.PROFILES}
            manifest = {
                "expected_statement_sha256": "1" * 64,
                "expected_rv_statement_sha256": "2" * 64,
                "source_closure_sha256": "3" * 64,
                "callee_expected_statement_sha256": "4" * 64,
            }
            logs = {name: "5" * 64 for name in finish.LOGS}
            with (
                patch.object(tick, "documented", return_value=[(reference, [(finish.FUNCTION, "L0")])]),
                patch.object(tick, "callers", return_value={}),
                patch.object(finish, "manifest", return_value=manifest),
                patch.object(finish, "check", return_value=artifacts),
                patch.object(finish.subprocess, "check_output", return_value="6" * 40),
            ):
                current = finish.receipt(root, root, finish.digest(finish.encode(manifest)), logs, artifacts)
                for candidate, valid in (
                    (current, True),
                    ({**current, "function": "crypto_hmac_key"}, False),
                    ({**current, "callee_fresh_kernel": []}, False),
                    ({**current, "artifacts": {key: value for key, value in artifacts.items()
                                               if key != "macos-x86_64-sha"}}, False),
                ):
                    with self.subTest(valid=valid, fields=candidate.keys()):
                        reference.write_text("## Results\n")
                        evidence.write_text(json.dumps(candidate))
                        tick.cli([str(root), str(root), "--hmac-finish-equal-receipt", str(evidence)])
                        rows = reference.read_text().splitlines()[-3:]
                        self.assertEqual([line.endswith("| ✅ |") for line in rows], [valid] * 3)


if __name__ == "__main__":
    unittest.main()
