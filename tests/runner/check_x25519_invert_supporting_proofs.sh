#!/bin/sh
set -eu
cd "$(dirname "$0")/../.."
output=build/verification
mkdir -p "$output"
rm -f "$output/x25519-invert-status.json" "$output/checked-equal-x25519-invert.json"
python3 -I tests/runner/check_lean_dependencies.py > "$output/x25519-invert-dependencies.json"
python3 -I tests/runner/test_x25519_invert_registration.py
lake build +Proofs.X25519Invert:olean +Proofs.SailClaimAudit:olean
lake env lean tests/runner/lean/CheckX25519Invert.lean > "$output/x25519-invert-axioms.log"
python3 -I tests/runner/replay_audited_proofs.py Proofs.X25519Invert "$output/x25519-invert-axioms.log" > "$output/x25519-invert-kernel.log" 2>&1
python3 -I tests/runner/hmac_equal.py report --x25519-invert
