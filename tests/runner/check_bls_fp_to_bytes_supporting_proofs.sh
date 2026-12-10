#!/bin/sh
# Run with pinned Lean and LLVM and all seven baseline and six accelerated images.
set -eu
cd "$(dirname "$0")/../.."
output=build/verification
mkdir -p "$output"
rm -f "$output/bls-fp-to-bytes-status.json" "$output/checked-equal-bls-fp-to-bytes.json"
python3 -I tests/runner/check_lean_dependencies.py > "$output/bls-fp-to-bytes-dependencies.json"
python3 tests/runner/generate_bls_fp_to_bytes_standard_sail.py --check
lake build +Proofs.BlsFpToBytesStandardEqual:olean +Proofs.SailClaimAudit:olean
lake env lean tests/runner/lean/CheckBlsFpToBytesStandard.lean > "$output/bls-fp-to-bytes-axioms.log"
python3 -I tests/runner/check_bls_fp_to_bytes_standard_images.py > "$output/bls-fp-to-bytes-artifacts.json"
python3 -I tests/runner/replay_audited_proofs.py Proofs.BlsFpToBytesStandardEqual "$output/bls-fp-to-bytes-axioms.log" --isa-module ARM64 Proofs.BlsFpToBytes.ARMStandardEqual --isa-module RISCV64 Proofs.BlsFpToBytes.RISCVStandardEqual --isa-module X86_64 Proofs.BlsFpToBytesStandardEqual > "$output/bls-fp-to-bytes-kernel.log" 2>&1
python3 -I tests/runner/hmac_equal.py report --bls-fp-to-bytes
