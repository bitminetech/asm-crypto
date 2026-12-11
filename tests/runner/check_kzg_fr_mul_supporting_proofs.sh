#!/bin/sh
# Run with the pinned Lean toolchain and all thirteen linked profiles.
set -eu
cd "$(dirname "$0")/../.."
output=build/verification
mkdir -p "$output"
rm -f "$output/kzg-fr-mul-status.json" "$output/checked-equal-kzg-fr-mul.json"
python3 -I tests/runner/check_lean_dependencies.py > "$output/kzg-fr-mul-dependencies.json"
python3 -I tests/runner/generate_riscv64_sail_decode.py --image kzg-fr-mul --output lean --module-prefix Proofs.RISCV64.Generated --check
lake build +Proofs.KzgFrMul:olean +Proofs.SailClaimAudit:olean
lake env lean tests/runner/lean/ExpectedKzgFrMul.lean > "$output/kzg-fr-mul-typed.log"
lake env lean tests/runner/lean/KzgFrMulVectors.lean > "$output/kzg-fr-mul-vectors.log"
lake env lean tests/runner/lean/CheckKzgFrMul.lean > "$output/kzg-fr-mul-axioms.log"
python3 -I tests/runner/check_kzg_fr_mul_linked_images.py > "$output/kzg-fr-mul-artifacts.json"
python3 -I tests/runner/replay_audited_proofs.py Proofs.KzgFrMul "$output/kzg-fr-mul-axioms.log" \
  --isa-module ARM64 Proofs.KzgFrMul.ARMEqual \
  --isa-module X86_64 Proofs.KzgFrMul.X86Equal \
  --isa-module RISCV64 Proofs.KzgFrMul.RISCVEqual > "$output/kzg-fr-mul-kernel.log" 2>&1
python3 -I tests/runner/hmac_equal.py report --kzg-fr-mul
