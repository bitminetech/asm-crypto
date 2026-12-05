import base64
import gzip
import unittest
from pathlib import Path
from unittest.mock import patch

from hmac_equal import COMPACT_MANIFEST, HMAC, raw_json, sha256, validate_manifest
from read_equal_manifest import decode, pack_sources


class ManifestTransportTests(unittest.TestCase):
    def setUp(self):
        self.root = Path("candidate-checkout")
        self.selected = {"schema": 1, "expected_statement": "checked type", "source_closure_sha256": "a" * 64}
        self.raw = raw_json(self.selected)
        self.digest = sha256(self.raw)
        self.pinned = {field: self.selected[field] for field in ("expected_statement", "source_closure_sha256")}
        self.compact = COMPACT_MANIFEST + raw_json(self.pinned)

    def test_compact_transport_uses_the_full_manifest_digest(self):
        transported = decode(base64.b64encode(gzip.compress(self.compact)))
        with patch("hmac_equal.manifest", return_value=self.selected) as derive:
            self.assertEqual(validate_manifest(self.root, transported, self.digest), self.selected)
        derive.assert_called_once_with(self.root, HMAC)

    def test_compact_transport_rejects_changes_to_statement_or_closure(self):
        for field, changed in [("expected_statement", "different type"), ("source_closure_sha256", "b" * 64)]:
            with self.subTest(field=field), patch("hmac_equal.manifest", return_value={**self.selected, field: changed}):
                with self.assertRaisesRegex(ValueError, "semantic source closure differ"):
                    validate_manifest(self.root, self.compact, self.digest)

    def test_compact_transport_requires_an_external_full_digest(self):
        with patch("hmac_equal.manifest", return_value=self.selected):
            for invalid in ("", sha256(self.compact)):
                with self.subTest(invalid=invalid), self.assertRaisesRegex(ValueError, "manifest digest differs"):
                    validate_manifest(self.root, self.compact, invalid)

    def test_compact_transport_requires_statement_and_closure_in_the_payload(self):
        with patch("hmac_equal.manifest", return_value=self.selected):
            missing = COMPACT_MANIFEST + raw_json({"expected_statement": "checked type"})
            with self.assertRaisesRegex(ValueError, "invalid compact"):
                validate_manifest(self.root, missing, self.digest)
            stale = COMPACT_MANIFEST + raw_json({**self.pinned, "expected_statement": "other type"})
            with self.assertRaisesRegex(ValueError, "semantic source closure differ"):
                validate_manifest(self.root, stale, self.digest)

    def test_old_transport_still_checks_candidate_semantics(self):
        with patch("hmac_equal.manifest", return_value=self.selected):
            self.assertEqual(validate_manifest(self.root, self.raw, self.digest), self.selected)
        stale = {**self.selected, "expected_statement": "different type"}
        with patch("hmac_equal.manifest", return_value=stale):
            with self.assertRaisesRegex(ValueError, "semantic source closure differ"):
                validate_manifest(self.root, self.raw, self.digest)

    def test_shared_source_table_reads_all_six_parts(self):
        sources = {f"source/{index}.lean": sha256(str(index).encode()) for index in range(20)}
        canonical = raw_json({"source_sha256": sources})
        table = pack_sources(canonical).decode()
        encoded = pack_sources(canonical, sources)
        suffixes = ("", "_SUFFIX", "_TAIL", "_FINAL", "_EXTRA", "_END")
        step = len(table) // len(suffixes)
        parts = {
            "EXPECTED_SOURCE_TABLE_B64" + suffix: table[index * step:(index + 1) * step]
            for index, suffix in enumerate(suffixes[:-1])
        }
        parts["EXPECTED_SOURCE_TABLE_B64_END"] = table[(len(suffixes) - 1) * step:]
        with patch.dict("os.environ", parts):
            self.assertEqual(decode(encoded), canonical)
