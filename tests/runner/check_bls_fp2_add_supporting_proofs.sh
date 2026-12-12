#!/bin/sh
# Run with the pinned Lean toolchain and all 13 linked profiles.
set -eu
cd "$(dirname "$0")/../.."
output=build/verification
mkdir -p "$output"
rm -f "$output/bls-fp2-add-status.json" "$output/checked-equal-bls-fp2-add.json"
python3 -I tests/runner/check_lean_dependencies.py > "$output/bls-fp2-add-dependencies.json"
python3 -I tests/runner/generate_riscv64_sail_decode.py --image bls-fp2-add-standard --output lean --module-prefix Proofs.RISCV64.Generated --check
lake build +Proofs.BlsFp2AddStandardEqual:olean +Proofs.SailClaimAudit:olean
lake env lean --tstack=400000 tests/runner/lean/BlsFp2AddVectors.lean > "$output/bls-fp2-add-vectors.log"
lake env lean --tstack=400000 tests/runner/lean/ExpectedBlsFp2AddStandard.lean > "$output/bls-fp2-add-statement.log"
lake env lean --tstack=400000 tests/runner/lean/CheckBlsFp2Add.lean > "$output/bls-fp2-add-axioms.log"
python3 -I tests/runner/check_bls_fp2_add_standard_linked_images.py > "$output/bls-fp2-add-artifacts.json"
python3 -I tests/runner/test_bls_fp2_add_standard_linked_images.py
python3 -I tests/runner/test_bls_fp2_add_registration.py
python3 -I tests/runner/replay_audited_proofs.py Proofs.BlsFp2AddStandardEqual "$output/bls-fp2-add-axioms.log" > "$output/bls-fp2-add-kernel.log" 2>&1
python3 -I tests/runner/hmac_equal.py report --bls-fp2-add
