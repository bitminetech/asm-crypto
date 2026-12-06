#!/bin/sh
# Run with the pinned Lean toolchain and all three Linux runners.
set -eu
cd "$(dirname "$0")/../.."
output=build/verification
mkdir -p "$output"
rm -f "$output/hmac-sha256-status.json" "$output/checked-equal-hmac-sha256.json"
python3 -I tests/runner/check_lean_dependencies.py > "$output/hmac-sha256-dependencies.json"
lake build +Proofs.HMACSHA256:olean +Proofs.SailClaimAudit:olean
lake env lean tests/runner/lean/CheckHmacSHA256.lean > "$output/hmac-sha256-axioms.log"
python3 -I tests/runner/replay_audited_proofs.py Proofs.HMACSHA256 "$output/hmac-sha256-axioms.log" > "$output/hmac-sha256-kernel.log" 2>&1
python3 -I tests/runner/hmac_equal.py report
