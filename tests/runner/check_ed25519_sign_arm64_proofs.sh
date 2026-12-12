#!/bin/sh
set -eu
cd "$(dirname "$0")/../.."
output=build/verification
mkdir -p "$output"
ulimit -s 262144
lake build +Proofs.Ed25519Sign.ARM64Equal:olean
lake env lean --tstack=400000 tests/runner/lean/Ed25519SignARM64Expected.lean
lake env lean --tstack=400000 --run tests/runner/lean/Ed25519SignARM64Linked.lean   > "$output/ed25519-sign-arm64-linked-expected.json"
python3 -I tests/runner/check_ed25519_sign_entry_image.py   --arm64-linked "$output/ed25519-sign-arm64-linked-expected.json"   > "$output/ed25519-sign-arm64-qualified-images.json"
lake env lean --tstack=400000 --run tests/runner/lean/ReplayEqual.lean   Proofs.Ed25519Sign.ARM64Equal   Crypto.Ed25519.Sign.ARM64.ed25519_sign.equal   Crypto.Ed25519.Sign.ARM64.Schedule.preservesFPCR   Crypto.Ed25519.Sign.signature_composition
