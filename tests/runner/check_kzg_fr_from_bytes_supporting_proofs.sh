#!/bin/sh
# Use the pinned Lean toolchain and all thirteen linked profiles.
set -eu
cd "$(dirname "$0")/../.."
output=build/verification
mkdir -p "$output"
rm -f "$output/kzg-fr-from-bytes-status.json" "$output/checked-equal-kzg-fr-from-bytes.json"
python3 -I tests/runner/check_lean_dependencies.py > "$output/kzg-fr-from-bytes-dependencies.json"
python3 -I tests/runner/generate_riscv64_sail_decode.py --image kzg-fr-from-bytes --output lean --module-prefix Proofs.RISCV64.Generated --check
lake build +Proofs.KzgFrFromBytes:olean +Proofs.SailClaimAudit:olean
lake env lean --tstack=400000 tests/runner/lean/ExpectedKzgFrFromBytes.lean > "$output/kzg-fr-from-bytes-typed.log"
lake env lean --tstack=400000 tests/runner/lean/KzgFrFromBytesVectors.lean > "$output/kzg-fr-from-bytes-vectors.log"
lake env lean --tstack=400000 tests/runner/lean/CheckKzgFrFromBytes.lean > "$output/kzg-fr-from-bytes-axioms.log"
python3 -I tests/runner/check_kzg_fr_from_bytes_linked_images.py > "$output/kzg-fr-from-bytes-artifacts.json"
python3 -I tests/runner/replay_audited_proofs.py Proofs.KzgFrFromBytes "$output/kzg-fr-from-bytes-axioms.log" \
  --isa-module ARM64 Proofs.KzgFrFromBytes.ARMEqual \
  --isa-module X86_64 Proofs.KzgFrFromBytes.X86Equal \
  --isa-module RISCV64 Proofs.KzgFrFromBytes.RISCVEqual \
  --lean-thread-stack-kb 400000 > "$output/kzg-fr-from-bytes-kernel.log" 2>&1
python3 -I tests/runner/hmac_equal.py report --kzg-fr-from-bytes
