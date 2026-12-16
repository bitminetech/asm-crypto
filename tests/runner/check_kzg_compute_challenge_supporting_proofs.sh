#!/bin/sh
# Run with pinned Lean and LLVM, all thirteen linked profiles and the KZG vectors.
set -eu
cd "$(dirname "$0")/../.."
output=build/verification
mkdir -p "$output"
rm -f "$output/kzg-compute-challenge-status.json" "$output/checked-equal-kzg-compute-challenge.json"
ulimit -s 524288
python3 -I tests/runner/check_lean_dependencies.py > "$output/kzg-compute-challenge-dependencies.json"
lake build +Proofs.KzgComputeChallengeEqual:olean +Proofs.SailClaimAudit:olean +Proofs.KzgComputeChallenge.ARMFPCR:olean
lake env lean --tstack=400000 --trust=0 tests/runner/lean/ExpectedKzgComputeChallenge.lean > "$output/kzg-compute-challenge-statement.log"
lake env lean --tstack=400000 --trust=0 tests/runner/lean/KzgComputeChallengeVectors.lean > "$output/kzg-compute-challenge-vectors.log"
lake env lean --tstack=400000 --trust=0 tests/runner/lean/CheckKzgComputeChallenge.lean > "$output/kzg-compute-challenge-axioms.log"
python3 -I tests/runner/replay_audited_proofs.py Proofs.KzgComputeChallengeEqual "$output/kzg-compute-challenge-axioms.log" \
  --lean-thread-stack-kb 400000 \
  --isa-module ARM64 Proofs.KzgComputeChallenge.ARMEqual \
  --isa-module RISCV64 Proofs.KzgComputeChallenge.RISCVEqual \
  --isa-module X86_64 Proofs.KzgComputeChallenge.X86Equal > "$output/kzg-compute-challenge-kernel.log" 2>&1
lake env lean --tstack=400000 --run tests/runner/lean/ReplayEqual.lean Proofs.KzgComputeChallenge.ARMFPCR \
  Crypto.Kzg.ComputeChallenge.ARM64.execution_framed > "$output/kzg-compute-challenge-fpcr-kernel.log" 2>&1
python3 -I tests/runner/check_kzg_compute_challenge_linked_images.py > "$output/kzg-compute-challenge-artifacts.json"
python3 -I tests/runner/test_kzg_compute_challenge_linked_mutations.py > "$output/kzg-compute-challenge-mutations.log"
tests/runner/check_kzg_compute_challenge_native.sh
python3 -I tests/runner/hmac_equal.py report --kzg-compute-challenge
