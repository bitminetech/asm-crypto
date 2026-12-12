#!/bin/sh
# Run with the pinned Lean toolchain and all 13 linked profiles.
set -eu
cd "$(dirname "$0")/../.."
output=build/verification
mkdir -p "$output"
rm -f "$output/bls-fp2-sub-status.json" "$output/checked-equal-bls-fp2-sub.json"
python3 -I tests/runner/check_lean_dependencies.py > "$output/bls-fp2-sub-dependencies.json"
python3 -I tests/runner/generate_riscv64_sail_decode.py --image bls-fp2-sub-standard --output lean --module-prefix Proofs.RISCV64.Generated --check
lake build +Proofs.BlsFp2SubStandardEqual:olean +Proofs.SailClaimAudit:olean
lake env lean --tstack=400000 tests/runner/lean/BlsFp2SubVectors.lean > "$output/bls-fp2-sub-vectors.log"
lake env lean --tstack=400000 tests/runner/lean/ExpectedBlsFp2SubStandard.lean > "$output/bls-fp2-sub-statement.log"
lake env lean --tstack=400000 tests/runner/lean/CheckBlsFp2Sub.lean > "$output/bls-fp2-sub-axioms.log"
python3 -I tests/runner/check_bls_fp2_sub_standard_linked_images.py > "$output/bls-fp2-sub-artifacts.json"
python3 -I tests/runner/test_bls_fp2_sub_standard_linked_images.py
python3 -I tests/runner/test_bls_fp2_sub_registration.py
python3 -I tests/runner/replay_audited_proofs.py Proofs.BlsFp2SubStandardEqual "$output/bls-fp2-sub-axioms.log" > "$output/bls-fp2-sub-kernel.log" 2>&1
python3 -I tests/runner/hmac_equal.py report --bls-fp2-sub
