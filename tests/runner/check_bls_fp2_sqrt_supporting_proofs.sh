#!/bin/sh
# Run with the pinned Lean toolchain and all seven target builds.
set -eu
cd "$(dirname "$0")/../.."
output=build/verification
mkdir -p "$output"
rm -f "$output/bls-fp2-sqrt-status.json" "$output/checked-equal-bls-fp2-sqrt.json"
python3 -I tests/runner/check_lean_dependencies.py > "$output/bls-fp2-sqrt-dependencies.json"
lake build +Proofs.BlsFp2SqrtEqual:olean +Proofs.BlsFp2Sqrt.SailClaimAudit:olean
lake env lean --tstack=400000 tests/runner/lean/BlsFp2SqrtVectors.lean > "$output/bls-fp2-sqrt-vectors.log"
lake env lean --tstack=400000 tests/runner/lean/CheckBlsFp2Sqrt.lean > "$output/bls-fp2-sqrt-axioms.log"
python3 -I tests/runner/check_bls_fp2_sqrt_linked_images.py > "$output/bls-fp2-sqrt-artifacts.json"
python3 -I tests/runner/replay_audited_proofs.py Proofs.BlsFp2SqrtEqual "$output/bls-fp2-sqrt-axioms.log" \
  --isa-module ARM64 Proofs.BlsFp2Sqrt.ARMEqual \
  --isa-module X86_64 Proofs.BlsFp2Sqrt.X86_64Equal \
  --isa-module RISCV64 Proofs.BlsFp2Sqrt.RISCV64Equal > "$output/bls-fp2-sqrt-kernel.log" 2>&1
python3 -I tests/runner/hmac_equal.py report --bls-fp2-sqrt
