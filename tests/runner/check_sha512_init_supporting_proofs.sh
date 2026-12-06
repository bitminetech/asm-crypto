#!/bin/sh
# Run with the pinned Lean toolchain and all seven target builds.
set -eu
cd "$(dirname "$0")/../.."
output=build/verification
mkdir -p "$output"
rm -f "$output/sha512-init-status.json" "$output/checked-equal-sha512-init.json"
python3 -I tests/runner/check_lean_dependencies.py > "$output/sha512-init-dependencies.json"
python3 -I tests/runner/test_sha512_init_registration.py
lake build +Proofs.SHA512Init:olean +Proofs.SailClaimAudit:olean
lake env lean tests/runner/lean/SHA512InitVectors.lean > "$output/sha512-init-vectors.log"
lake env lean tests/runner/lean/CheckSHA512Init.lean > "$output/sha512-init-axioms.log"
python3 -I tests/runner/replay_audited_proofs.py Proofs.SHA512Init "$output/sha512-init-axioms.log" > "$output/sha512-init-kernel.log" 2>&1
python3 -I tests/runner/hmac_equal.py report --sha512-init
