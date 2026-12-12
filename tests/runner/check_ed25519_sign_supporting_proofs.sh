#!/bin/sh
set -eu
cd "$(dirname "$0")/../.."
export SOURCE_DATE_EPOCH=0
ulimit -s 262144
out=build/verification
vectors=${ED25519_SIGN_PRODUCTION_VECTORS:-vectors}
mkdir -p "$out"
rm -f "$out/checked-equal-ed25519-sign.json" "$out/ed25519-sign-status.json"
python3 -I tests/runner/ed25519_sign_evidence.py
python3 -I tests/runner/test_ed25519_sign_entry_image.py > "$out/ed25519-sign-mutations.log" 2>&1
sh tests/runner/check_ed25519_sign_native.sh > "$out/ed25519-sign-production.log"
lake env lean --tstack=400000 --run tests/runner/lean/Ed25519SignVectors.lean \
    "$vectors/ed25519-rfc8032.bin" "$vectors/ed25519-generated.bin" > "$out/ed25519-sign-reference-vectors.log"
python3 -I tests/runner/hmac_equal.py report --ed25519-sign
