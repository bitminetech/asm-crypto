#!/bin/sh
# Use the pinned Lean toolchain and all thirteen linked profiles.
set -eu
cd "$(dirname "$0")/../.."
output=build/verification
mkdir -p "$output"
rm -f "$output/kzg-roots-of-unity-status.json" "$output/checked-equal-kzg-roots-of-unity.json"
python3 -I tests/runner/check_lean_dependencies.py > "$output/kzg-roots-of-unity-dependencies.json"
python3 -I tests/runner/generate_riscv64_sail_decode.py --image kzg-roots-of-unity-qualified --output lean --module-prefix Proofs.RISCV64.Generated --check
lake build +Proofs.KzgRootsOfUnity:olean +Proofs.SailClaimAudit:olean
lake env lean --tstack=400000 tests/runner/lean/ExpectedKzgRootsOfUnity.lean > "$output/kzg-roots-of-unity-typed.log"
lake env lean --tstack=400000 lean/Proofs/KzgRootsOfUnity/Vectors.lean > "$output/kzg-roots-of-unity-vectors.log"
lake env lean --tstack=400000 tests/runner/lean/CheckKzgRootsOfUnity.lean > "$output/kzg-roots-of-unity-axioms.log"
python3 -I tests/runner/check_kzg_roots_of_unity_linked_images.py > "$output/kzg-roots-of-unity-artifacts.json"
python3 -I tests/runner/replay_audited_proofs.py Proofs.KzgRootsOfUnity "$output/kzg-roots-of-unity-axioms.log" \
  --isa-module ARM64 Proofs.KzgRootsOfUnity.Qualified.ARMEqual \
  --isa-module X86_64 Proofs.KzgRootsOfUnity.Qualified.X86Equal \
  --isa-module RISCV64 Proofs.KzgRootsOfUnity.Qualified.RISCVEqual \
  --lean-thread-stack-kb 400000 > "$output/kzg-roots-of-unity-kernel.log" 2>&1
python3 -I tests/runner/hmac_equal.py report --kzg-roots-of-unity
