#!/bin/sh
# Run with the pinned Lean toolchain and all seven target builds.
set -eu
cd "$(dirname "$0")/../.."
output=build/verification
mkdir -p "$output"
rm -f "$output/x25519-cswap-status.json" "$output/checked-equal-x25519-cswap.json"
python3 -I tests/runner/check_lean_dependencies.py > "$output/x25519-cswap-dependencies.json"
lake build +Proofs.X25519Cswap:olean +Proofs.SailClaimAudit:olean
lake env lean --run tests/runner/lean/X25519CswapVectors.lean > "$output/x25519-cswap-vectors.log"
lake env lean tests/runner/lean/CheckX25519Cswap.lean > "$output/x25519-cswap-axioms.log"
python3 -I tests/runner/replay_audited_proofs.py Proofs.X25519Cswap "$output/x25519-cswap-axioms.log" > "$output/x25519-cswap-kernel.log" 2>&1
python3 -I tests/runner/hmac_equal.py report --x25519-cswap
