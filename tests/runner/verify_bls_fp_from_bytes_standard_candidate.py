#!/usr/bin/env python3
"""Validate an externally selected candidate pin against a checkout.

The caller supplies both the outside-checkout pin path and its independently
selected SHA-256. This script does not select or endorse either value.
"""
import hashlib, json, pathlib, subprocess, sys

root = pathlib.Path(sys.argv[1]).resolve(strict=True)
pin_path = pathlib.Path(sys.argv[2]).resolve(strict=True)
approved_sha = sys.argv[3]
if pin_path.is_relative_to(root):
    raise SystemExit("pin must be outside candidate checkout")
raw = pin_path.read_bytes()
if hashlib.sha256(raw).hexdigest() != approved_sha:
    raise SystemExit("external manifest digest mismatch")
pin = json.loads(raw)
if subprocess.check_output(["git", "-C", str(root), "rev-parse", "HEAD"], text=True).strip() != pin["producer"]:
    raise SystemExit("candidate producer differs")
if subprocess.check_output(["git", "-C", str(root), "status", "--porcelain"], text=True).strip():
    raise SystemExit("candidate checkout is not clean")
statement = root / "tests/runner/lean/CheckBlsFpFromBytesStandard.lean"
if hashlib.sha256(statement.read_bytes()).hexdigest() != pin["expected_statement_sha256"]:
    raise SystemExit("expected-statement pin mismatch")
sys.path.insert(0, str(root / "tests/runner"))
import hmac_equal
current = hmac_equal.source_hashes(root, hmac_equal.BLS_FP_FROM_BYTES)
closure = hashlib.sha256(hmac_equal.raw_json(current)).hexdigest()
if closure != pin["source_closure_sha256"]:
    raise SystemExit("semantic source closure mismatch")
print("EXPECTED STATEMENT PASS", pin["expected_statement_sha256"])
print("SOURCE CLOSURE PASS", closure, "files", len(current))
print("PRODUCER PASS", pin["producer"])
