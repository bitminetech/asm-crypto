#!/bin/sh
set -eu
cd "$(dirname "$0")/../.."
output=build/verification
mkdir -p "$output"
ulimit -s 262144
rm -f "$output/ed25519-hash-status.json" "$output/checked-equal-ed25519-hash.json"
python3 -I tests/runner/check_lean_dependencies.py > "$output/ed25519-hash-dependencies.json"
python3 -I tests/runner/test_ed25519_hash_registration.py
python3 -I tests/runner/ed25519_hash_evidence.py
sh tests/runner/check_ed25519_hash_native.sh
python3 -I tests/runner/hmac_equal.py report --ed25519-hash
