#!/bin/sh
# Run with the pinned Lean toolchain and all seven target builds.
set -eu
cd "$(dirname "$0")/../.."
output=build/verification
mkdir -p "$output"
rm -f "$output/chacha20-poly1305-status.json" "$output/checked-equal-chacha20-poly1305.json"
python3 -I tests/runner/check_lean_dependencies.py > "$output/chacha20-poly1305-dependencies.json"
lake build +Proofs.ChaCha20Poly1305:olean +Proofs.SailClaimAudit:olean
lake env lean tests/runner/lean/CheckChaCha20Poly1305.lean > "$output/chacha20-poly1305-axioms.log"
echo "Replaying all six ChaCha20-Poly1305 statements and their dependencies in a fresh kernel"
python3 -I tests/runner/replay_audited_proofs.py Proofs.ChaCha20Poly1305 "$output/chacha20-poly1305-axioms.log" > "$output/chacha20-poly1305-kernel.log" 2>&1
python3 -I tests/runner/hmac_equal.py report --aead
