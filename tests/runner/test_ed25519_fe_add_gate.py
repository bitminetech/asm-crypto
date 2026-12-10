#!/usr/bin/env python3
"""Fail-closed checks for the addition proof and RFC evidence."""
from dataclasses import replace
from pathlib import Path
import sys
from tempfile import TemporaryDirectory
import unittest
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parent))
from hmac_equal import (ED25519_FE_ADD, check_ed25519_fe_add_artifacts,
                        ed25519_add_bridge_checks, evidence, receipt_fields, checked_receipt)

class Ed25519AddGateTests(unittest.TestCase):
    def test_profile_set(self):
        profiles = {key: {} for key in ED25519_FE_ADD.claims}
        with patch("check_ed25519_fe_add_linked_images.check", return_value=profiles):
            self.assertEqual(check_ed25519_fe_add_artifacts(Path("build"), "nm", Path(".")), profiles)
        for broken in ({k:v for k,v in profiles.items() if k != "linux-arm64-sha"}, {**profiles, "extra": {}}):
            with patch("check_ed25519_fe_add_linked_images.check", return_value=broken):
                with self.assertRaisesRegex(ValueError, "seven baseline and six accelerated"):
                    check_ed25519_fe_add_artifacts(Path("build"), "nm", Path("."))

    def test_missing_and_duplicate_evidence_fail(self):
        roots = sorted(ED25519_FE_ADD.theorems)
        bridge = ed25519_add_bridge_checks()["rfc8032_field_axiom_audit"]
        files = {
            "ed25519-fe-add-axioms.log": "".join(f"AXIOMS PASS {x}: []\n" for x in roots),
            "ed25519-fe-add-kernel.log": "".join(f"KERNEL PASS {x}\n" for x in roots),
            "ed25519-fe-add-rfc-axioms.log": "".join(f"AXIOMS PASS {x}: []\n" for x in bridge),
            "ed25519-fe-add-rfc-kernel.log": "".join(f"KERNEL PASS {x}\n" for x in bridge),
        }
        with TemporaryDirectory() as td:
            output = Path(td)
            for name, contents in files.items(): (output/name).write_text(contents)
            proof = replace(ED25519_FE_ADD, check_artifacts=lambda *_: {})
            with patch("hmac_equal.commit", return_value="head"), patch("hmac_equal.source_hashes", return_value={}):
                self.assertEqual(evidence(output, output, output, proof)["rfc8032_field_axiom_audit"], bridge)
                for name, contents in files.items():
                    for broken in ("", contents + contents.splitlines(keepends=True)[0]):
                        (output/name).write_text(broken)
                        with self.assertRaises(ValueError, msg=name): evidence(output, output, output, proof)
                    (output/name).write_text(contents)
                support = evidence(output, output, output, proof)
                selected = receipt_fields(output, output, "pin", proof)
                self.assertEqual(checked_receipt(output, output, selected, "pin", support, proof), selected)
                for key in ed25519_add_bridge_checks():
                    altered = dict(support); altered[key] = None
                    with self.assertRaisesRegex(ValueError, key): checked_receipt(output, output, selected, "pin", altered, proof)

if __name__ == "__main__": unittest.main()
