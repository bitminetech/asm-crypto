#!/bin/sh
# Use the pinned Lean toolchain and all thirteen linked profiles.
set -eu
cd "$(dirname "$0")/../.."
output=build/verification
mkdir -p "$output"
rm -f "$output/kzg-fr-inverse-status.json" "$output/checked-equal-kzg-fr-inverse.json"
python3 -I tests/runner/check_lean_dependencies.py > "$output/kzg-fr-inverse-dependencies.json"
python3 -I tests/runner/generate_riscv64_sail_decode.py --image kzg-fr-inverse-qualified --output lean --module-prefix Proofs.RISCV64.Generated --check
lake build +Proofs.KzgFrInverse:olean +Proofs.SailClaimAudit:olean
lake env lean --tstack=400000 tests/runner/lean/ExpectedKzgFrInverse.lean > "$output/kzg-fr-inverse-typed.log"
lake env lean --tstack=400000 lean/Proofs/KzgFrInverse/Vectors.lean > "$output/kzg-fr-inverse-vectors.log"
lake env lean --tstack=400000 tests/runner/lean/CheckKzgFrInverse.lean > "$output/kzg-fr-inverse-axioms.log"
python3 -I tests/runner/check_kzg_fr_inverse_qualified_images.py > "$output/kzg-fr-inverse-artifacts.json"
python3 -I tests/runner/replay_audited_proofs.py Proofs.KzgFrInverse "$output/kzg-fr-inverse-axioms.log" \
  --isa-module ARM64 Proofs.KzgFrInverse.ARMQualified \
  --isa-module X86_64 Proofs.KzgFrInverse.X86Qualified \
  --isa-module RISCV64 Proofs.KzgFrInverse.RISCVQualified \
  --lean-thread-stack-kb 400000 > "$output/kzg-fr-inverse-kernel.log" 2>&1
python3 -I tests/runner/hmac_equal.py report --kzg-fr-inverse
