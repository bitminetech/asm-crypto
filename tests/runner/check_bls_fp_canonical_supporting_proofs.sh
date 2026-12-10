#!/bin/sh
# Run with pinned Lean and LLVM and all seven baseline and six accelerated images.
set -eu
cd "$(dirname "$0")/../.."
output=build/verification
mkdir -p "$output"
rm -f "$output/bls-fp-canonical-status.json" "$output/checked-equal-bls-fp-canonical.json"
python3 -I tests/runner/check_lean_dependencies.py > "$output/bls-fp-canonical-dependencies.json"
python3 -I tests/runner/generate_bls_fp_canonical_standard_sail.py --check
lake build +Proofs.BlsFpCanonicalStandardEqual:olean +Proofs.SailClaimAudit:olean
lake env lean tests/runner/lean/CheckBlsFpCanonicalStandard.lean > "$output/bls-fp-canonical-axioms.log"
python3 -I tests/runner/check_bls_fp_canonical_standard_images.py > "$output/bls-fp-canonical-artifacts.json"
python3 -I tests/runner/replay_audited_proofs.py Proofs.BlsFpCanonicalStandardEqual "$output/bls-fp-canonical-axioms.log" --isa-module ARM64 Proofs.BlsFpCanonical.ARMStandardEqual --isa-module RISCV64 Proofs.BlsFpCanonical.RISCVStandardEqual --isa-module X86_64 Proofs.BlsFpCanonicalStandardEqual > "$output/bls-fp-canonical-kernel.log" 2>&1
python3 -I tests/runner/hmac_equal.py report --bls-fp-canonical
