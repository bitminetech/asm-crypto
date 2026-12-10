#!/bin/sh
# Run with pinned Lean and LLVM and all seven baseline and six accelerated images.
set -eu
cd "$(dirname "$0")/../.."
output=build/verification
mkdir -p "$output"
rm -f "$output/bls-fp-pow-status.json" "$output/checked-equal-bls-fp-pow.json"
python3 -I tests/runner/check_lean_dependencies.py > "$output/bls-fp-pow-dependencies.json"
python3 tests/runner/generate_riscv64_sail_decode.py --output lean --module-prefix Proofs.RISCV64.Generated --image bls-fp-pow-standard --check
lake build +Proofs.BlsFpPowStandardEqual:olean +Proofs.SailClaimAudit:olean
lake env lean --tstack=400000 tests/runner/lean/BlsFpPowVectors.lean > "$output/bls-fp-pow-vectors.log"
lake env lean --tstack=400000 tests/runner/lean/CheckBlsFpPowStandard.lean > "$output/bls-fp-pow-axioms.log"
python3 -I tests/runner/check_bls_fp_pow_standard_linked_images.py > "$output/bls-fp-pow-artifacts.json"
python3 -I tests/runner/replay_audited_proofs.py Proofs.BlsFpPowStandardEqual "$output/bls-fp-pow-axioms.log" --isa-module ARM64 Proofs.BlsFpPow.ARMStandardAmbient --isa-module RISCV64 Proofs.BlsFpPow.RISCVStandardAmbient --isa-module X86_64 Proofs.BlsFpPow.X86StandardAmbient > "$output/bls-fp-pow-kernel.log" 2>&1
python3 -I tests/runner/hmac_equal.py report --bls-fp-pow
