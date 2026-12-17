#!/bin/sh
# Run with pinned Lean and LLVM, all thirteen linked profiles and the KZG vectors.
set -eu
cd "$(dirname "$0")/../.."
output=build/verification
mkdir -p "$output"
rm -f "$output/kzg-compute-kzg-proof-status.json" "$output/checked-equal-kzg-compute-kzg-proof.json"
ulimit -s 524288
python3 -I tests/runner/check_lean_dependencies.py > "$output/kzg-compute-kzg-proof-dependencies.json"
lake build +Proofs.KzgComputeKzgProofEqual:olean +Proofs.SailClaimAudit:olean +Proofs.KzgComputeKzgProof.ARMFPCR:olean
lake env lean --tstack=400000 --trust=0 tests/runner/lean/ExpectedKzgComputeKzgProof.lean > "$output/kzg-compute-kzg-proof-statement.log"
lake env lean --tstack=400000 --trust=0 tests/runner/lean/KzgComputeKzgProofVectors.lean > "$output/kzg-compute-kzg-proof-vectors.log"
lake env lean --tstack=400000 --trust=0 tests/runner/lean/CheckKzgComputeKzgProof.lean > "$output/kzg-compute-kzg-proof-axioms.log"
python3 -I tests/runner/replay_audited_proofs.py Proofs.KzgComputeKzgProofEqual "$output/kzg-compute-kzg-proof-axioms.log" \
  --lean-thread-stack-kb 400000 \
  --isa-module ARM64 Proofs.KzgComputeKzgProof.ARMEqual \
  --isa-module RISCV64 Proofs.KzgComputeKzgProof.RISCVEqual \
  --isa-module X86_64 Proofs.KzgComputeKzgProof.X86Equal > "$output/kzg-compute-kzg-proof-kernel.log" 2>&1
lake env lean --tstack=400000 --run tests/runner/lean/ReplayEqual.lean Proofs.KzgComputeKzgProof.ARMFPCR \
  Crypto.Kzg.ComputeKzgProof.ARM64.execution_framed > "$output/kzg-compute-kzg-proof-fpcr-kernel.log" 2>&1
python3 -I tests/runner/check_kzg_compute_kzg_proof_linked_images.py > "$output/kzg-compute-kzg-proof-artifacts.json"
python3 -I tests/runner/test_kzg_compute_kzg_proof_linked_mutations.py > "$output/kzg-compute-kzg-proof-mutations.log"
tests/runner/check_kzg_compute_kzg_proof_native.sh
python3 -I tests/runner/hmac_equal.py report --kzg-compute-kzg-proof
