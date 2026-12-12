#!/bin/sh
# Run with the pinned Lean toolchain and all 13 linked profiles.
set -eu
cd "$(dirname "$0")/../.."
output=build/verification
mkdir -p "$output"
rm -f "$output/bls-fp2-mul-nr-status.json" "$output/checked-equal-bls-fp2-mul-nr.json"
python3 -I tests/runner/check_lean_dependencies.py > "$output/bls-fp2-mul-nr-dependencies.json"
python3 -I tests/runner/generate_riscv64_sail_decode.py --image bls-fp2-mul-nr-standard --output lean --module-prefix Proofs.RISCV64.Generated --check
lake build +Proofs.BlsFp2MulNrStandardEqual:olean +Proofs.SailClaimAudit:olean
lake env lean --tstack=400000 tests/runner/lean/BlsFp2MulNrVectors.lean > "$output/bls-fp2-mul-nr-vectors.log"
lake env lean --tstack=400000 tests/runner/lean/ExpectedBlsFp2MulNrStandard.lean > "$output/bls-fp2-mul-nr-statement.log"
lake env lean --tstack=400000 tests/runner/lean/CheckBlsFp2MulNr.lean > "$output/bls-fp2-mul-nr-axioms.log"
python3 -I tests/runner/check_bls_fp2_mul_nr_standard_linked_images.py > "$output/bls-fp2-mul-nr-artifacts.json"
python3 -I tests/runner/test_bls_fp2_mul_nr_standard_linked_images.py
python3 -I tests/runner/test_bls_fp2_mul_nr_registration.py
python3 -I tests/runner/replay_audited_proofs.py Proofs.BlsFp2MulNrStandardEqual "$output/bls-fp2-mul-nr-axioms.log" > "$output/bls-fp2-mul-nr-kernel.log" 2>&1
python3 -I tests/runner/hmac_equal.py report --bls-fp2-mul-nr
