#!/bin/sh
# Run with pinned Lean and LLVM, all thirteen linked profiles and the KZG vectors.
set -eu
cd "$(dirname "$0")/../.."
output=build/verification
mkdir -p "$output"
rm -f "$output/kzg-interpolate-status.json" "$output/checked-equal-kzg-interpolate.json"
ulimit -s 524288
python3 -I tests/runner/check_lean_dependencies.py > "$output/kzg-interpolate-dependencies.json"
lake build +Proofs.KzgInterpolateEqual:olean +Proofs.SailClaimAudit:olean +Proofs.KzgInterpolate.ARMFPCR:olean
lake env lean --tstack=400000 --trust=0 tests/runner/lean/ExpectedKzgInterpolate.lean > "$output/kzg-interpolate-statement.log"
lake env lean --tstack=400000 --trust=0 tests/runner/lean/KzgInterpolateVectors.lean > "$output/kzg-interpolate-vectors.log"
lake env lean --tstack=400000 --trust=0 tests/runner/lean/CheckKzgInterpolate.lean > "$output/kzg-interpolate-axioms.log"
python3 -I tests/runner/replay_audited_proofs.py Proofs.KzgInterpolateEqual "$output/kzg-interpolate-axioms.log" \
  --lean-thread-stack-kb 400000 \
  --isa-module ARM64 Proofs.KzgInterpolate.ARMEqual \
  --isa-module RISCV64 Proofs.KzgInterpolate.RISCVEqual \
  --isa-module X86_64 Proofs.KzgInterpolate.X86Equal > "$output/kzg-interpolate-kernel.log" 2>&1
lake env lean --tstack=400000 --run tests/runner/lean/ReplayEqual.lean Proofs.KzgInterpolate.ARMFPCR \
  Crypto.Kzg.Interpolate.ARM64.execution_framed > "$output/kzg-interpolate-fpcr-kernel.log" 2>&1
python3 -I tests/runner/check_kzg_interpolate_linked_images.py > "$output/kzg-interpolate-artifacts.json"
python3 -I tests/runner/test_kzg_interpolate_linked_mutations.py > "$output/kzg-interpolate-mutations.log"
tests/runner/check_kzg_interpolate_native.sh
python3 -I tests/runner/hmac_equal.py report --kzg-interpolate
