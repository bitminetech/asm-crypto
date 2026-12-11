#!/bin/sh
# Use the pinned Lean toolchain and all thirteen linked profiles.
set -eu
cd "$(dirname "$0")/../.."
output=build/verification
mkdir -p "$output"
rm -f "$output/kzg-fr-from-digest-status.json" "$output/checked-equal-kzg-fr-from-digest.json"
python3 -I tests/runner/check_lean_dependencies.py > "$output/kzg-fr-from-digest-dependencies.json"
python3 -I tests/runner/generate_riscv64_sail_decode.py --image kzg-fr-from-digest --output lean --module-prefix Proofs.RISCV64.Generated --check
lake build +Proofs.KzgFrFromDigest:olean +Proofs.SailClaimAudit:olean
lake env lean --tstack=400000 tests/runner/lean/ExpectedKzgFrFromDigest.lean > "$output/kzg-fr-from-digest-typed.log"
lake env lean --tstack=400000 tests/runner/lean/KzgFrFromDigestVectors.lean > "$output/kzg-fr-from-digest-vectors.log"
lake env lean --tstack=400000 tests/runner/lean/CheckKzgFrFromDigest.lean > "$output/kzg-fr-from-digest-axioms.log"
python3 -I tests/runner/check_kzg_fr_from_digest_linked_images.py > "$output/kzg-fr-from-digest-artifacts.json"
python3 -I tests/runner/replay_audited_proofs.py Proofs.KzgFrFromDigest "$output/kzg-fr-from-digest-axioms.log" \
  --isa-module ARM64 Proofs.KzgFrFromDigest.ARMEqual \
  --isa-module X86_64 Proofs.KzgFrFromDigest.X86Equal \
  --isa-module RISCV64 Proofs.KzgFrFromDigest.RISCVEqual \
  --lean-thread-stack-kb 400000 > "$output/kzg-fr-from-digest-kernel.log" 2>&1
python3 -I tests/runner/hmac_equal.py report --kzg-fr-from-digest
