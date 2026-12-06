#!/bin/sh
# Run with the pinned Lean toolchain and all seven target builds.
set -eu
cd "$(dirname "$0")/../.."
output=build/verification
mkdir -p "$output"
rm -f "$output/bls-fp-sqrt-status.json" "$output/checked-equal-bls-fp-sqrt.json"
python3 -I tests/runner/check_lean_dependencies.py > "$output/bls-fp-sqrt-dependencies.json"
lake build +Proofs.BlsFpSqrtEqual:olean +Proofs.SailClaimAudit:olean
lake env lean --tstack=400000 tests/runner/lean/BlsFpSqrtVectors.lean > "$output/bls-fp-sqrt-vectors.log"
lake env lean --tstack=400000 tests/runner/lean/CheckBlsFpSqrt.lean > "$output/bls-fp-sqrt-axioms.log"
python3 -I tests/runner/check_bls_fp_sqrt_linked_images.py > "$output/bls-fp-sqrt-artifacts.json"
python3 -I tests/runner/replay_audited_proofs.py Proofs.BlsFpSqrtEqual "$output/bls-fp-sqrt-axioms.log" \
    --isa-module ARM64 Proofs.BlsFpSqrt.ARMEqual \
    --isa-module X86_64 Proofs.BlsFpSqrt.X86Equal \
    --isa-module RISCV64 Proofs.BlsFpSqrt.RISCVEqual > "$output/bls-fp-sqrt-kernel.log" 2>&1
python3 -I tests/runner/hmac_equal.py report --bls-fp-sqrt
