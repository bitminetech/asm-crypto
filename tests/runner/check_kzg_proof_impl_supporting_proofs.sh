#!/bin/sh
# Run with pinned Lean and LLVM, all thirteen linked profiles and the KZG vectors.
set -eu
cd "$(dirname "$0")/../.."
output=build/verification
mkdir -p "$output"
rm -f "$output/kzg-proof-impl-status.json" "$output/checked-equal-kzg-proof-impl.json"
ulimit -s 524288
python3 -I tests/runner/check_lean_dependencies.py > "$output/kzg-proof-impl-dependencies.json"
lake build +Proofs.KzgProofImplEqual:olean +Proofs.KzgProofImpl.Reduction:olean +Proofs.SailClaimAudit:olean +Proofs.KzgProofImpl.ARMFPCR:olean
lake env lean --tstack=400000 --trust=0 tests/runner/lean/ExpectedKzgProofImpl.lean > "$output/kzg-proof-impl-statement.log"
lake env lean --tstack=400000 --trust=0 tests/runner/lean/KzgProofImplVectors.lean > "$output/kzg-proof-impl-vectors.log"
lake env lean --tstack=400000 --trust=0 tests/runner/lean/CheckKzgProofImpl.lean > "$output/kzg-proof-impl-axioms.log"
python3 -I tests/runner/replay_audited_proofs.py Proofs.KzgProofImplEqual "$output/kzg-proof-impl-axioms.log" \
  --lean-thread-stack-kb 400000 \
  --isa-module ARM64 Proofs.KzgProofImpl.ARMEqual \
  --isa-module RISCV64 Proofs.KzgProofImpl.RISCVEqual \
  --isa-module X86_64 Proofs.KzgProofImpl.X86Equal > "$output/kzg-proof-impl-kernel.log" 2>&1
lake env lean --tstack=400000 --run tests/runner/lean/ReplayEqual.lean Proofs.KzgProofImpl.ARMFPCR \
  Crypto.Kzg.ProofImpl.ARM64.FramedSchedule.preservesFPCR Crypto.Kzg.ProofImpl.ARM64.referenceWithFPCR Crypto.Kzg.ProofImpl.ARM64.pairedWithFPCR > "$output/kzg-proof-impl-fpcr-kernel.log" 2>&1
python3 -I tests/runner/check_kzg_proof_impl_linked_images.py > "$output/kzg-proof-impl-artifacts.json"
python3 -I tests/runner/test_kzg_proof_impl_linked_mutations.py > "$output/kzg-proof-impl-mutations.log"
tests/runner/check_kzg_proof_impl_native.sh
python3 -I tests/runner/hmac_equal.py report --kzg-proof-impl
