#!/bin/sh
# Run with the pinned Lean toolchain and all thirteen artifact profiles.
set -eu
cd "$(dirname "$0")/../.."
output=build/verification
mkdir -p "$output"
rm -f "$output/bls-fp-inverse-status.json" "$output/checked-equal-bls-fp-inverse.json"
python3 -I tests/runner/check_lean_dependencies.py > "$output/bls-fp-inverse-dependencies.json"
lake build +Proofs.BlsFpInverseStandardEqual:olean +Proofs.SailClaimAudit:olean
lake env lean --tstack=400000 tests/runner/lean/BlsFpInverseVectors.lean > "$output/bls-fp-inverse-vectors.log"
lake env lean tests/runner/lean/ExpectedBlsFpInverseStandard.lean > "$output/bls-fp-inverse-statement.log"
lake env lean --tstack=400000 tests/runner/lean/CheckBlsFpInverse.lean > "$output/bls-fp-inverse-axioms.log"
python3 -I tests/runner/check_bls_fp_inverse_standard_linked_images.py > "$output/bls-fp-inverse-artifacts.json"
python3 -I tests/runner/replay_audited_proofs.py Proofs.BlsFpInverseStandardEqual "$output/bls-fp-inverse-axioms.log" \
    --isa-module ARM64 Proofs.BlsFpInverse.ARMStandardAmbient \
    --isa-module X86_64 Proofs.BlsFpInverse.X86StandardAmbient \
    --isa-module RISCV64 Proofs.BlsFpInverse.RISCVStandardAmbient > "$output/bls-fp-inverse-kernel.log" 2>&1
python3 -I tests/runner/hmac_equal.py report --bls-fp-inverse
