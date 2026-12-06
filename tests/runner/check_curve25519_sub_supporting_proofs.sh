#!/bin/sh
# Run with pinned Lean, the X25519 addition proofs, and all seven target builds.
set -eu
cd "$(dirname "$0")/../.."
output=build/verification
mkdir -p "$output"
rm -f "$output/x25519-sub-status.json" "$output/checked-equal-x25519-sub.json" \
      "$output/ed25519-fe-sub-status.json" "$output/checked-equal-ed25519-fe-sub.json"
python3 -I tests/runner/check_lean_dependencies.py > "$output/curve25519-sub-dependencies.json"
python3 -I tests/runner/check_curve25519_sub_linked_images.py > "$output/curve25519-sub-artifacts.json"
python3 -I tests/runner/test_curve25519_sub_registration.py
lake build +Proofs.Curve25519Sub:olean +Proofs.SailClaimAudit:olean
lake env lean tests/runner/lean/Curve25519SubVectors.lean > "$output/curve25519-sub-vectors.log"
lake env lean tests/runner/lean/CheckCurve25519Sub.lean > "$output/curve25519-sub-axioms.log"
python3 -I tests/runner/replay_audited_proofs.py Proofs.Curve25519Sub "$output/curve25519-sub-axioms.log" > "$output/curve25519-sub-kernel.log" 2>&1
grep -F '.x25519_sub.equal:' "$output/curve25519-sub-axioms.log" > "$output/x25519-sub-axioms.log"
grep -F '.ed25519_fe_sub.equal:' "$output/curve25519-sub-axioms.log" > "$output/ed25519-fe-sub-axioms.log"
python3 -I tests/runner/hmac_equal.py report --x25519-sub
python3 -I tests/runner/hmac_equal.py report --ed25519-fe-sub
