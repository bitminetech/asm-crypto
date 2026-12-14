#!/bin/sh
# Run with pinned Lean and LLVM, all thirteen linked profiles and the BLS vectors.
set -eu
cd "$(dirname "$0")/../.."
output=build/verification
mkdir -p "$output"
rm -f "$output/bls-g1-add-affine-status.json" "$output/checked-equal-bls-g1-add-affine.json"
ulimit -s 524288
python3 -I tests/runner/check_lean_dependencies.py > "$output/bls-g1-add-affine-dependencies.json"
lake build +Proofs.BlsG1AddAffineEqual:olean +Proofs.SailClaimAudit:olean
lake env lean --tstack=400000 --trust=0 tests/runner/lean/ExpectedBlsG1AddAffine.lean > "$output/bls-g1-add-affine-statement.log"
lake env lean --tstack=400000 tests/runner/lean/BlsG1AddAffineVectors.lean > "$output/bls-g1-add-affine-vectors.log"
lake env lean --tstack=400000 tests/runner/lean/CheckBlsG1AddAffine.lean > "$output/bls-g1-add-affine-axioms.log"
python3 -I tests/runner/replay_audited_proofs.py Proofs.BlsG1AddAffineEqual "$output/bls-g1-add-affine-axioms.log" \
  --lean-thread-stack-kb 400000 \
  --isa-module ARM64 Proofs.BlsG1AddAffine.ARMAmbient \
  --isa-module RISCV64 Proofs.BlsG1AddAffine.RISCVAmbient \
  --isa-module X86_64 Proofs.BlsG1AddAffineEqual > "$output/bls-g1-add-affine-kernel.log" 2>&1
lake env lean --tstack=400000 --run tests/runner/lean/ReplayEqual.lean Proofs.BlsG1AddAffine.ARMFPCR \
  Crypto.BlsG1AddAffine.ARM64.FramedSchedule.preservesFPCR > "$output/bls-g1-add-affine-fpcr-kernel.log" 2>&1
python3 -I tests/runner/check_bls_g1_add_affine_linked_images.py > "$output/bls-g1-add-affine-artifacts.json"
python3 -I tests/runner/test_bls_g1_add_affine_linked_images.py > "$output/bls-g1-add-affine-mutations.log"
lake env lean --run tests/runner/lean/GenerateBlsG1AddAffine.lean > "$output/bls-g1-add-affine-inputs.txt"
tests/runner/check_bls_g1_add_affine_native.sh
python3 -I tests/runner/hmac_equal.py report --bls-g1-add-affine
