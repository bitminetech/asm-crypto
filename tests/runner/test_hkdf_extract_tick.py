#!/usr/bin/env python3
"""Tick rendering requires a current, complete 13-profile HKDF extract receipt."""

import json
from pathlib import Path
import sys
from tempfile import TemporaryDirectory
import unittest
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parent))

import hkdf_extract_equal as entry
import tick_tables as tick


class EntryTickTests(unittest.TestCase):
    def test_pinned_receipt_only_awards_entry_tick_with_all_profiles(self):
        with TemporaryDirectory() as temporary:
            root = Path(temporary)
            reference = root / "hkdf.md"
            evidence = root / "receipt.json"
            for system, isa in tick.SUPPORTED:
                (root / f"results-{system}-{isa}.txt").write_text(
                    f"FUNCTION {entry.FUNCTION} PASS\n"
                )

            artifacts = {target: {"image_sha256": entry.digest(target.encode())} for target in entry.PROFILES}
            manifest = {
                "expected_statement_sha256": "1" * 64,
                "expected_rv_statement_sha256": "2" * 64,
                "source_closure_sha256": "3" * 64,
                "callee_source_closure_sha256": {callee.FUNCTION: "8" * 64 for callee in entry.CALLEES},
                "callee_statement_sha256": {
                    callee.EXPECTED: "4" * 64 for callee in entry.CALLEES
                },
            }
            logs = {name: "5" * 64 for name in entry.LOGS}
            with (
                patch.object(tick, "documented", return_value=[(reference, [(entry.FUNCTION, "L2")])]),
                patch.object(tick, "callers", return_value={}),
                patch.object(entry, "manifest", return_value=manifest),
                patch.object(entry, "check", return_value=artifacts),
                patch.object(entry.subprocess, "check_output", return_value="6" * 40),
            ):
                current = entry.receipt(root, root, entry.digest(entry.encode(manifest)), logs, artifacts)
                for candidate, valid in (
                    (current, True),
                    ({**current, "function": "crypto_hmac_sha256"}, False),
                    ({**current, "callee_fresh_kernel": {name: claims
                        for name, claims in current["callee_fresh_kernel"].items()
                        if name != "crypto_hmac_sha256"}}, False),
                    ({**current, "callee_statement_sha256": {}}, False),
                    ({**current, "callee_source_closure_sha256": {}}, False),
                    ({**current, "profiles": {name: value for name, value in entry.PROFILES.items()
                                              if name != "windows-x86_64-sha"}}, False),
                    ({**current, "git_commit": "7" * 40}, False),
                    ({k: v for k, v in current.items() if k != "expected_rv_statement_sha256"}, False),
                    ({**current, "artifacts": {key: value for key, value in artifacts.items()
                                               if key != "macos-x86_64-sha"}}, False),
                ):
                    with self.subTest(valid=valid, fields=candidate.keys()):
                        reference.write_text("## Results\n")
                        evidence.write_text(json.dumps(candidate))
                        tick.cli([str(root), str(root), "--hkdf-extract-equal-receipt", str(evidence)])
                        rows = reference.read_text().splitlines()[-3:]
                        self.assertEqual([line.endswith("| ✅ |") for line in rows], [valid] * 3)


if __name__ == "__main__":
    unittest.main()
