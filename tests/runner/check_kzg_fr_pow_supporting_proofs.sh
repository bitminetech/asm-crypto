#!/bin/sh
# Use the pinned Lean toolchain and all thirteen linked profiles.
set -eu
cd "$(dirname "$0")/../.."
output=build/verification
mkdir -p "$output"
rm -f "$output/kzg-fr-pow-status.json" "$output/checked-equal-kzg-fr-pow.json"
python3 -I tests/runner/check_lean_dependencies.py > "$output/kzg-fr-pow-dependencies.json"
python3 -I tests/runner/generate_riscv64_sail_decode.py --image kzg-fr-pow --output lean --module-prefix Proofs.RISCV64.Generated --check
lake build +Proofs.KzgFrPow:olean +Proofs.SailClaimAudit:olean
lake env lean --tstack=400000 tests/runner/lean/ExpectedKzgFrPow.lean > "$output/kzg-fr-pow-typed.log"
lake env lean --tstack=400000 lean/Proofs/KzgFrPow/Vectors.lean > "$output/kzg-fr-pow-vectors.log"
lake env lean --tstack=400000 tests/runner/lean/CheckKzgFrPow.lean > "$output/kzg-fr-pow-axioms.log"
python3 -I tests/runner/check_kzg_fr_pow_linked_images.py > "$output/kzg-fr-pow-artifacts.json"
python3 -I tests/runner/replay_audited_proofs.py Proofs.KzgFrPow "$output/kzg-fr-pow-axioms.log" \
  --isa-module ARM64 Proofs.KzgFrPow.ARMQualified \
  --isa-module X86_64 Proofs.KzgFrPow.X86Equal \
  --isa-module RISCV64 Proofs.KzgFrPow.RISCVEqual \
  --lean-thread-stack-kb 400000 > "$output/kzg-fr-pow-kernel.log" 2>&1
python3 -I tests/runner/hmac_equal.py report --kzg-fr-pow
