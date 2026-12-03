#!/bin/sh
# Run with the pinned Lean toolchain and all seven target builds.
set -eu
cd "$(dirname "$0")/../.."
output=build/verification
mkdir -p "$output"
rm -f "$output/chacha20-status.json" "$output/checked-equal-chacha20.json"
python3 -I tests/runner/check_lean_dependencies.py > "$output/chacha20-dependencies.json"
lake build +Proofs.ChaCha20:olean +Proofs.SailClaimAudit:olean
lake env lean tests/runner/lean/CheckChaCha20.lean > "$output/chacha20-axioms.log"
echo "Replaying all six ChaCha20 statements and their imports in a fresh kernel"
lake env leanchecker --fresh Proofs.ChaCha20 > "$output/chacha20-kernel.log" 2>&1
python3 -I tests/runner/hmac_equal.py report --chacha
