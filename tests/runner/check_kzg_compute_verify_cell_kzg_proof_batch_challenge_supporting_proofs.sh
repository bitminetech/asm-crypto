#!/bin/sh
# Run with pinned Lean and LLVM, all thirteen linked profiles and the KZG vectors.
set -eu
cd "$(dirname "$0")/../.."
output=build/verification
mkdir -p "$output"
rm -f "$output/kzg-compute-verify-cell-kzg-proof-batch-challenge-status.json" "$output/checked-equal-kzg-compute-verify-cell-kzg-proof-batch-challenge.json"
ulimit -s 524288
python3 -I tests/runner/check_lean_dependencies.py > "$output/kzg-compute-verify-cell-kzg-proof-batch-challenge-dependencies.json"
lake build +Proofs.KzgComputeVerifyCellKzgProofBatchChallengeEqual:olean +Proofs.SailClaimAudit:olean +Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.ARMFPCR:olean
lake env lean --tstack=400000 --trust=0 tests/runner/lean/ExpectedKzgComputeVerifyCellKzgProofBatchChallenge.lean > "$output/kzg-compute-verify-cell-kzg-proof-batch-challenge-statement.log"
lake env lean --tstack=400000 --trust=0 tests/runner/lean/KzgComputeVerifyCellKzgProofBatchChallengeVectors.lean > "$output/kzg-compute-verify-cell-kzg-proof-batch-challenge-vectors.log"
lake env lean --tstack=400000 --trust=0 tests/runner/lean/CheckKzgComputeVerifyCellKzgProofBatchChallenge.lean > "$output/kzg-compute-verify-cell-kzg-proof-batch-challenge-axioms.log"
python3 -I tests/runner/replay_audited_proofs.py Proofs.KzgComputeVerifyCellKzgProofBatchChallengeEqual "$output/kzg-compute-verify-cell-kzg-proof-batch-challenge-axioms.log" \
  --lean-thread-stack-kb 400000 \
  --isa-module ARM64 Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.ARMEqual \
  --isa-module RISCV64 Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.RISCVEqual \
  --isa-module X86_64 Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.X86Equal > "$output/kzg-compute-verify-cell-kzg-proof-batch-challenge-kernel.log" 2>&1
lake env lean --tstack=400000 --run tests/runner/lean/ReplayEqual.lean Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.ARMFPCR \
  Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.ARM64.execution_framed > "$output/kzg-compute-verify-cell-kzg-proof-batch-challenge-fpcr-kernel.log" 2>&1
python3 -I tests/runner/check_kzg_compute_verify_cell_kzg_proof_batch_challenge_linked_images.py > "$output/kzg-compute-verify-cell-kzg-proof-batch-challenge-artifacts.json"
python3 -I tests/runner/test_kzg_compute_verify_cell_kzg_proof_batch_challenge_linked_mutations.py > "$output/kzg-compute-verify-cell-kzg-proof-batch-challenge-mutations.log"
tests/runner/check_kzg_compute_verify_cell_kzg_proof_batch_challenge_native.sh
python3 -I tests/runner/hmac_equal.py report --kzg-compute-verify-cell-kzg-proof-batch-challenge
