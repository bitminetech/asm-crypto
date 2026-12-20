#!/bin/sh
# Run with the pinned Lean toolchain and all thirteen artifact profiles.
set -eu
cd "$(dirname "$0")/../.."
build=${ASM_CRYPTO_BUILD:-build}
output=${ASM_CRYPTO_VERIFICATION_OUTPUT:-"$build/verification"}
export ASM_CRYPTO_BUILD="$build" ASM_CRYPTO_VERIFICATION_OUTPUT="$output"
mkdir -p "$output"
ulimit -s 524288
rm -f "$output/kzg-verify-blob-kzg-proof-status.json" "$output/checked-equal-kzg-verify-blob-kzg-proof.json"
python3 -I tests/runner/check_lean_dependencies.py > "$output/kzg-verify-blob-kzg-proof-dependencies.json"
python3 -I tests/runner/check_kzg_verify_blob_kzg_proof_linked_images.py --build "$build" > "$output/kzg-verify-blob-kzg-proof-artifacts.json"
lake build +Proofs.KzgVerifyBlobKzgProofEqual:olean +Proofs.KzgVerifyBlobKzgProof.SailClaimAudit:olean
lake env lean --trust=0 --tstack=400000 tests/runner/lean/KzgVerifyBlobKzgProofVectors.lean > "$output/kzg-verify-blob-kzg-proof-vectors.log"
lake env lean --trust=0 --tstack=400000 tests/runner/lean/ExpectedKzgVerifyBlobKzgProofStandard.lean > "$output/kzg-verify-blob-kzg-proof-statement.log"
lake env lean --trust=0 --tstack=400000 tests/runner/lean/CheckKzgVerifyBlobKzgProof.lean > "$output/kzg-verify-blob-kzg-proof-axioms.log"
python3 -I tests/runner/replay_audited_proofs.py Proofs.KzgVerifyBlobKzgProofEqual "$output/kzg-verify-blob-kzg-proof-axioms.log" \
    --lean-thread-stack-kb 400000 \
    --isa-module ARM64 Proofs.KzgVerifyBlobKzgProof.ARMEqual \
    --isa-module X86_64 Proofs.KzgVerifyBlobKzgProof.X86Equal \
    --isa-module RISCV64 Proofs.KzgVerifyBlobKzgProof.RISCVEqual > "$output/kzg-verify-blob-kzg-proof-kernel.log" 2>&1
{
    lake env lean --trust=0 --tstack=400000 --run tests/runner/lean/ReplayEqual.lean Proofs.KzgVerifyBlobKzgProof.ARMInvocation \
        Crypto.Kzg.VerifyBlobKzgProof.ARM64.Stages.Call.realize
    lake env lean --trust=0 --tstack=400000 --run tests/runner/lean/ReplayEqual.lean Proofs.KzgVerifyBlobKzgProof.ARMHardware \
        Crypto.Kzg.VerifyBlobKzgProof.ARM64.Stages.Scheduled.preservesFPCR
} > "$output/kzg-verify-blob-kzg-proof-fpcr-kernel.log" 2>&1
python3 -I tests/runner/test_kzg_verify_blob_kzg_proof_linked_images.py --build "$build" > "$output/kzg-verify-blob-kzg-proof-mutations.log"
tests/runner/check_kzg_verify_blob_kzg_proof_native.sh
python3 -I tests/runner/hmac_equal.py report --kzg-verify-blob-kzg-proof --build "$build" --evidence "$output"
