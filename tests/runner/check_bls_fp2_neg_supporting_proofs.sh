#!/bin/sh
# Run with the pinned Lean toolchain and all 13 target profiles.
set -eu
cd "$(dirname "$0")/../.."
output=build/verification
mkdir -p "$output"
rm -f "$output/bls-fp2-neg-status.json" "$output/checked-equal-bls-fp2-neg.json"
python3 -I tests/runner/check_lean_dependencies.py > "$output/bls-fp2-neg-dependencies.json"
python3 tests/runner/generate_riscv64_sail_decode.py --image bls-fp2-neg --output lean --module-prefix Proofs.RISCV64.Generated --check
lake build +Proofs.BlsFp2NegStandardEqual:olean +Proofs.SailClaimAudit:olean
lake env lean tests/runner/lean/BlsFp2NegVectors.lean > "$output/bls-fp2-neg-vectors.log"
lake env lean --tstack=400000 tests/runner/lean/ExpectedBlsFp2NegStandard.lean > "$output/bls-fp2-neg-statement.log"
lake env lean tests/runner/lean/CheckBlsFp2Neg.lean > "$output/bls-fp2-neg-axioms.log"
python3 -I tests/runner/check_bls_fp2_neg_standard_linked_images.py > "$output/bls-fp2-neg-artifacts.json"
python3 -I tests/runner/check_bls_fp2_neg_standard_linked_images.py --accelerated > "$output/bls-fp2-neg-accelerated-artifacts.json"
python3 -I tests/runner/replay_audited_proofs.py Proofs.BlsFp2NegStandardEqual "$output/bls-fp2-neg-axioms.log" > "$output/bls-fp2-neg-kernel.log" 2>&1
python3 -I tests/runner/hmac_equal.py report --bls-fp2-neg
