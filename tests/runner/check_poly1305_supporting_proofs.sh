#!/bin/sh
# Run with the pinned Lean toolchain and all seven target builds.
set -eu
cd "$(dirname "$0")/../.."
output=build/verification
mkdir -p "$output"
rm -f "$output/poly1305-status.json" "$output/checked-equal-poly1305.json"
python3 -I tests/runner/check_lean_dependencies.py > "$output/poly1305-dependencies.json"
lake build +Proofs.Poly1305:olean +Proofs.SailClaimAudit:olean
lake env lean tests/runner/lean/CheckPoly1305.lean > "$output/poly1305-axioms.log"
echo "Replaying all three Poly1305 MAC statements and their dependencies in a fresh kernel"
python3 -I tests/runner/replay_audited_proofs.py Proofs.Poly1305 "$output/poly1305-axioms.log" > "$output/poly1305-kernel.log" 2>&1
python3 -I tests/runner/hmac_equal.py report --poly1305
