#!/bin/sh
# Run with the pinned Lean toolchain and all three Linux runners.
set -eu
cd "$(dirname "$0")/../.."
output=build/verification
mkdir -p "$output"
rm -f "$output/hkdf-sha256-status.json" "$output/checked-equal-hkdf-sha256.json"
python3 -I tests/runner/check_lean_dependencies.py > "$output/hkdf-sha256-dependencies.json"
lake build +Proofs.HKDFSHA256:olean +Proofs.SailClaimAudit:olean
lake env lean tests/runner/lean/CheckHkdfSHA256.lean > "$output/hkdf-sha256-axioms.log"
echo "Replaying all six HKDF statements and their dependencies in a fresh kernel"
python3 -I tests/runner/replay_audited_proofs.py Proofs.HKDFSHA256 "$output/hkdf-sha256-axioms.log" > "$output/hkdf-sha256-kernel.log" 2>&1
python3 -I tests/runner/hmac_equal.py report --hkdf
