#!/bin/sh
# Run with the pinned Lean toolchain and all seven target builds.
set -eu
cd "$(dirname "$0")/../.."
output=build/verification
mkdir -p "$output"
rm -f "$output/bls-fp-neg-status.json" "$output/checked-equal-bls-fp-neg.json"
python3 -I tests/runner/test_bls_fp_neg_registration.py
python3 -I tests/runner/check_lean_dependencies.py > "$output/bls-fp-neg-dependencies.json"
lake build +Proofs.BlsFpNegEqual:olean +Proofs.SailClaimAudit:olean
lake env lean tests/runner/lean/BlsFpNegVectors.lean > "$output/bls-fp-neg-vectors.log"
lake env lean tests/runner/lean/CheckBlsFpNeg.lean > "$output/bls-fp-neg-axioms.log"
python3 -I tests/runner/check_bls_fp_neg_linked_images.py > "$output/bls-fp-neg-artifacts.json"
python3 -I tests/runner/check_bls_fp_neg_linked_images.py --accelerated > "$output/bls-fp-neg-accelerated-artifacts.json"
python3 -I tests/runner/replay_audited_proofs.py Proofs.BlsFpNegEqual "$output/bls-fp-neg-axioms.log" --isa-module ARM64 Proofs.BlsFpNeg.ARM64Ambient --isa-module X86_64 Proofs.BlsFpNeg.X86Ambient --isa-module RISCV64 Proofs.BlsFpNeg.RISCV64Ambient > "$output/bls-fp-neg-kernel.log" 2>&1
python3 -I tests/runner/hmac_equal.py report --bls-fp-neg
