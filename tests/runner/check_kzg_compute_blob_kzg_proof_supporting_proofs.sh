#!/bin/sh
# Run with pinned Lean and LLVM, all thirteen linked profiles and the KZG vectors.
set -eu
cd "$(dirname "$0")/../.."
output=build/verification
mkdir -p "$output"
rm -f "$output/kzg-compute-blob-kzg-proof-status.json" "$output/checked-equal-kzg-compute-blob-kzg-proof.json"
ulimit -s 524288
python3 -I tests/runner/check_lean_dependencies.py > "$output/kzg-compute-blob-kzg-proof-dependencies.json"
lake build +Proofs.KzgComputeBlobKzgProofEqual:olean +Proofs.SailClaimAudit:olean +Proofs.KzgComputeBlobKzgProof.ARMFPCR:olean
lake env lean --tstack=400000 --trust=0 tests/runner/lean/ExpectedKzgComputeBlobKzgProof.lean > "$output/kzg-compute-blob-kzg-proof-statement.log"
lake env lean --tstack=400000 --trust=0 tests/runner/lean/KzgComputeBlobKzgProofVectors.lean > "$output/kzg-compute-blob-kzg-proof-vectors.log"
lake env lean --tstack=400000 --trust=0 tests/runner/lean/CheckKzgComputeBlobKzgProof.lean > "$output/kzg-compute-blob-kzg-proof-axioms.log"
python3 -I tests/runner/replay_audited_proofs.py Proofs.KzgComputeBlobKzgProofEqual "$output/kzg-compute-blob-kzg-proof-axioms.log" \
  --lean-thread-stack-kb 400000 \
  --isa-module ARM64 Proofs.KzgComputeBlobKzgProof.ARMEqual \
  --isa-module RISCV64 Proofs.KzgComputeBlobKzgProof.RISCVEqual \
  --isa-module X86_64 Proofs.KzgComputeBlobKzgProof.X86Equal > "$output/kzg-compute-blob-kzg-proof-kernel.log" 2>&1
lake env lean --tstack=400000 --run tests/runner/lean/ReplayEqual.lean Proofs.KzgComputeBlobKzgProof.ARMFPCR \
  Crypto.Kzg.ComputeBlobKzgProof.ARM64.execution_framed > "$output/kzg-compute-blob-kzg-proof-fpcr-kernel.log" 2>&1
python3 -I tests/runner/check_kzg_compute_blob_kzg_proof_linked_images.py > "$output/kzg-compute-blob-kzg-proof-artifacts.json"
python3 -I tests/runner/test_kzg_compute_blob_kzg_proof_linked_mutations.py > "$output/kzg-compute-blob-kzg-proof-mutations.log"
tests/runner/check_kzg_compute_blob_kzg_proof_native.sh
python3 -I tests/runner/hmac_equal.py report --kzg-compute-blob-kzg-proof
