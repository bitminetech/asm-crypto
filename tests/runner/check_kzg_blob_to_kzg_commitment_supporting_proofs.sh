#!/bin/sh
# Run with pinned Lean and LLVM, all thirteen linked profiles and the KZG vectors.
set -eu
cd "$(dirname "$0")/../.."
output=build/verification
mkdir -p "$output"
rm -f "$output/kzg-blob-to-kzg-commitment-status.json" "$output/checked-equal-kzg-blob-to-kzg-commitment.json"
ulimit -s 524288
python3 -I tests/runner/check_lean_dependencies.py > "$output/kzg-blob-to-kzg-commitment-dependencies.json"
lake build +Proofs.KzgBlobToKzgCommitmentEqual:olean +Proofs.SailClaimAudit:olean +Proofs.KzgBlobToKzgCommitment.ARMFPCR:olean
lake env lean --tstack=400000 --trust=0 tests/runner/lean/ExpectedKzgBlobToKzgCommitment.lean > "$output/kzg-blob-to-kzg-commitment-statement.log"
lake env lean --tstack=400000 --trust=0 tests/runner/lean/KzgBlobToKzgCommitmentVectors.lean > "$output/kzg-blob-to-kzg-commitment-vectors.log"
lake env lean --tstack=400000 --trust=0 tests/runner/lean/CheckKzgBlobToKzgCommitment.lean > "$output/kzg-blob-to-kzg-commitment-axioms.log"
python3 -I tests/runner/replay_audited_proofs.py Proofs.KzgBlobToKzgCommitmentEqual "$output/kzg-blob-to-kzg-commitment-axioms.log" \
  --lean-thread-stack-kb 400000 \
  --isa-module ARM64 Proofs.KzgBlobToKzgCommitment.ARMEqual \
  --isa-module RISCV64 Proofs.KzgBlobToKzgCommitment.RISCVEqual \
  --isa-module X86_64 Proofs.KzgBlobToKzgCommitment.X86Equal > "$output/kzg-blob-to-kzg-commitment-kernel.log" 2>&1
lake env lean --tstack=400000 --run tests/runner/lean/ReplayEqual.lean Proofs.KzgBlobToKzgCommitment.ARMFPCR \
  Crypto.Kzg.BlobToKzgCommitment.ARM64.execution_framed > "$output/kzg-blob-to-kzg-commitment-fpcr-kernel.log" 2>&1
python3 -I tests/runner/check_kzg_blob_to_kzg_commitment_linked_images.py > "$output/kzg-blob-to-kzg-commitment-artifacts.json"
python3 -I tests/runner/test_kzg_blob_to_kzg_commitment_linked_mutations.py > "$output/kzg-blob-to-kzg-commitment-mutations.log"
tests/runner/check_kzg_blob_to_kzg_commitment_native.sh
python3 -I tests/runner/hmac_equal.py report --kzg-blob-to-kzg-commitment
