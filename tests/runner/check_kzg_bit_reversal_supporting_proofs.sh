#!/bin/sh
# Run with the pinned Lean toolchain and all seven target builds.
set -eu
cd "$(dirname "$0")/../.."
output=build/verification
mkdir -p "$output"
rm -f "$output/kzg-bit-reversal-status.json" "$output/checked-equal-kzg-bit-reversal.json"
python3 -I tests/runner/check_lean_dependencies.py > "$output/kzg-bit-reversal-dependencies.json"
lake build +Proofs.KzgBitReversalEqual:olean +Proofs.SailClaimAudit:olean
lake env lean tests/runner/lean/KzgBitReversalVectors.lean > "$output/kzg-bit-reversal-vectors.log"
lake env lean tests/runner/lean/CheckKzgBitReversal.lean > "$output/kzg-bit-reversal-axioms.log"
python3 -I tests/runner/check_kzg_bit_reversal_linked_images.py > "$output/kzg-bit-reversal-artifacts.json"
python3 -I tests/runner/replay_audited_proofs.py Proofs.KzgBitReversalEqual "$output/kzg-bit-reversal-axioms.log" > "$output/kzg-bit-reversal-kernel.log" 2>&1
python3 -I tests/runner/hmac_equal.py report --kzg-bit-reversal
