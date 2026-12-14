#!/usr/bin/env python3
"""Tick rendering requires a current, complete 13-profile AES four-block encryption receipt."""

import json
from pathlib import Path
import sys
from tempfile import TemporaryDirectory
import unittest
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parent))

import aes128_encrypt4_equal as entry
import tick_tables as tick


class Encrypt4TickTests(unittest.TestCase):
    def test_aggregate_aes_core_claim_cannot_award_expansion_tick(self):
        with TemporaryDirectory() as temporary:
            results = Path(temporary)
            claims = {}
            for system, isa in tick.SUPPORTED:
                (results / f"results-{system}-{isa}.txt").write_text(f"FUNCTION {entry.FUNCTION} PASS\n")
                claims[f"{system}-{isa}"] = (entry.FUNCTION,)
            table = tick.table(entry.FUNCTION, "L0", results, {isa: {} for isa, _ in tick.ISAS}, {},
                               aes_core_claims=claims)
            self.assertTrue(all(not row.endswith("| ✅ |") for row in table.splitlines()[-3:]))

    def test_pinned_receipt_only_awards_encrypt4_tick_with_all_profiles(self):
        with TemporaryDirectory() as temporary:
            root = Path(temporary)
            reference = root / "aes.md"
            evidence = root / "receipt.json"
            for system, isa in tick.SUPPORTED:
                (root / f"results-{system}-{isa}.txt").write_text(
                    f"FUNCTION {entry.FUNCTION} PASS\n"
                )

            artifacts = {target: {"image_sha256": entry.digest(target.encode())} for target in entry.PROFILES}
            manifest = {
                "expected_statement_sha256": "1" * 64,
                "source_closure_sha256": "3" * 64,

            }
            logs = {name: "5" * 64 for name in entry.LOGS}
            with (
                patch.object(tick, "documented", return_value=[(reference, [(entry.FUNCTION, "L0")])]),
                patch.object(tick, "callers", return_value={}),
                patch.object(entry, "manifest", return_value=manifest),
                patch.object(entry, "check", return_value=artifacts),
                patch.object(entry.subprocess, "check_output", return_value="6" * 40),
            ):
                current = entry.receipt(root, root, entry.digest(entry.encode(manifest)), logs, artifacts)
                for candidate, valid in (
                    (current, True),
                    ({**current, "function": "crypto_hmac_sha256"}, False),
                    ({**current, "fresh_kernel": entry.AUDIT}, False),
                    ({**current, "profiles": {name: value for name, value in entry.PROFILES.items()
                                              if name != "windows-x86_64-sha"}}, False),
                    ({**current, "git_commit": "7" * 40}, False),
                    ({k: v for k, v in current.items() if k != "expected_statement_sha256"}, False),
                    ({**current, "artifacts": {key: value for key, value in artifacts.items()
                                               if key != "macos-x86_64-sha"}}, False),
                ):
                    with self.subTest(valid=valid, fields=candidate.keys()):
                        reference.write_text("## Results\n")
                        evidence.write_text(json.dumps(candidate))
                        tick.cli([str(root), str(root), "--aes128-encrypt4-equal-receipt", str(evidence)])
                        rows = reference.read_text().splitlines()[-3:]
                        self.assertEqual([line.endswith("| ✅ |") for line in rows], [valid] * 3)


if __name__ == "__main__":
    unittest.main()
