#!/bin/sh
# Run with pinned Lean and LLVM, all thirteen linked profiles and the BLS vectors.
set -eu
cd "$(dirname "$0")/../.."
output=build/verification
mkdir -p "$output"
rm -f "$output/bls-swu-g-status.json" "$output/checked-equal-bls-swu-g.json"
ulimit -s 524288
python3 -I tests/runner/check_lean_dependencies.py > "$output/bls-swu-g-dependencies.json"
lake build +Proofs.BlsSwuGEqual:olean +Proofs.SailClaimAudit:olean
lake env lean --tstack=400000 --trust=0 tests/runner/lean/ExpectedBlsSwuG.lean > "$output/bls-swu-g-statement.log"
lake env lean --tstack=400000 tests/runner/lean/BlsSwuGVectors.lean > "$output/bls-swu-g-vectors.log"
lake env lean --tstack=400000 tests/runner/lean/CheckBlsSwuG.lean > "$output/bls-swu-g-axioms.log"
python3 -I tests/runner/replay_audited_proofs.py Proofs.BlsSwuGEqual "$output/bls-swu-g-axioms.log" \
  --lean-thread-stack-kb 400000 \
  --isa-module ARM64 Proofs.BlsSwuG.ARMAmbient \
  --isa-module RISCV64 Proofs.BlsSwuG.RISCVAmbient \
  --isa-module X86_64 Proofs.BlsSwuG.X86Ambient > "$output/bls-swu-g-kernel.log" 2>&1
lake env lean --tstack=400000 --run tests/runner/lean/ReplayEqual.lean Proofs.BlsSwuG.ARMFPCR \
  Crypto.BlsSwuG.ARM64.FramedSchedule.preservesFPCR > "$output/bls-swu-g-fpcr-kernel.log" 2>&1
python3 -I tests/runner/check_bls_swu_g_linked_images.py > "$output/bls-swu-g-artifacts.json"
python3 -I tests/runner/test_bls_swu_g_linked_images.py > "$output/bls-swu-g-mutations.log"
lake env lean --run tests/runner/lean/GenerateBlsSwuG.lean > "$output/bls-swu-g-inputs.txt"
tests/runner/check_bls_swu_g_native.sh
python3 -I tests/runner/hmac_equal.py report --bls-swu-g
