#!/bin/sh
# Run with the pinned Lean toolchain and all thirteen linked profiles.
set -eu
cd "$(dirname "$0")/../.."
output=build/verification
mkdir -p "$output"
rm -f "$output/bls-g2-neg-status.json" "$output/checked-equal-bls-g2-neg.json"
python3 -I tests/runner/check_lean_dependencies.py > "$output/bls-g2-neg-dependencies.json"
lake build +Proofs.BlsG2NegEqual:olean +Proofs.SailClaimAudit:olean
lake env lean tests/runner/lean/BlsG2NegVectors.lean > "$output/bls-g2-neg-vectors.log"
lake env lean tests/runner/lean/ExpectedBlsG2Neg.lean
python3 -I tests/runner/generate_riscv64_sail_decode.py --image bls-g2-neg --output lean --module-prefix Proofs.RISCV64.Generated --check
lake env lean tests/runner/lean/CheckBlsG2Neg.lean > "$output/bls-g2-neg-axioms.log"
python3 -I tests/runner/check_bls_g2_neg_linked_images.py > "$output/bls-g2-neg-artifacts.json"
python3 -I tests/runner/check_bls_g2_neg_linked_images.py --accelerated > "$output/bls-g2-neg-artifacts-accelerated.json"
python3 -I tests/runner/replay_audited_proofs.py Proofs.BlsG2NegEqual "$output/bls-g2-neg-axioms.log" > "$output/bls-g2-neg-kernel.log" 2>&1
python3 -I tests/runner/hmac_equal.py report --bls-g2-neg
