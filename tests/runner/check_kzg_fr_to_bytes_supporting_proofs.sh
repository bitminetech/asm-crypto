#!/bin/sh
# Use the pinned Lean toolchain and all thirteen linked profiles.
set -eu
cd "$(dirname "$0")/../.."
output=build/verification
mkdir -p "$output"
rm -f "$output/kzg-fr-to-bytes-status.json" "$output/checked-equal-kzg-fr-to-bytes.json"
python3 -I tests/runner/check_lean_dependencies.py > "$output/kzg-fr-to-bytes-dependencies.json"
python3 -I tests/runner/generate_riscv64_sail_decode.py --image kzg-fr-to-bytes --output lean --module-prefix Proofs.RISCV64.Generated --check
lake build +Proofs.KzgFrToBytes:olean +Proofs.SailClaimAudit:olean
lake env lean --tstack=400000 tests/runner/lean/ExpectedKzgFrToBytes.lean > "$output/kzg-fr-to-bytes-typed.log"
lake env lean --tstack=400000 tests/runner/lean/KzgFrToBytesVectors.lean > "$output/kzg-fr-to-bytes-vectors.log"
lake env lean --tstack=400000 tests/runner/lean/CheckKzgFrToBytes.lean > "$output/kzg-fr-to-bytes-axioms.log"
python3 -I tests/runner/check_kzg_fr_to_bytes_linked_images.py > "$output/kzg-fr-to-bytes-artifacts.json"
python3 -I tests/runner/replay_audited_proofs.py Proofs.KzgFrToBytes "$output/kzg-fr-to-bytes-axioms.log" \
  --isa-module ARM64 Proofs.KzgFrToBytes.ARMEqual \
  --isa-module X86_64 Proofs.KzgFrToBytes.X86Equal \
  --isa-module RISCV64 Proofs.KzgFrToBytes.RISCVEqual \
  --lean-thread-stack-kb 400000 > "$output/kzg-fr-to-bytes-kernel.log" 2>&1
python3 -I tests/runner/hmac_equal.py report --kzg-fr-to-bytes
