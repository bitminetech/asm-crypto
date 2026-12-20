#!/bin/sh
# Run with the pinned Lean toolchain and all thirteen artifact profiles.
set -eu
cd "$(dirname "$0")/../.."
build=${ASM_CRYPTO_BUILD:-build}
output=${ASM_CRYPTO_VERIFICATION_OUTPUT:-"$build/verification"}
export ASM_CRYPTO_BUILD="$build" ASM_CRYPTO_VERIFICATION_OUTPUT="$output"
mkdir -p "$output"
ulimit -s 524288
rm -f "$output/kzg-verify-kzg-proof-status.json" "$output/checked-equal-kzg-verify-kzg-proof.json"
python3 -I tests/runner/check_lean_dependencies.py > "$output/kzg-verify-kzg-proof-dependencies.json"
python3 -I tests/runner/check_kzg_verify_kzg_proof_linked_images.py --build "$build" > "$output/kzg-verify-kzg-proof-artifacts.json"
lake build +Proofs.KzgVerifyKzgProofEqual:olean +Proofs.KzgVerifyKzgProof.SailClaimAudit:olean
lake env lean --trust=0 --tstack=400000 tests/runner/lean/KzgVerifyKzgProofVectors.lean > "$output/kzg-verify-kzg-proof-vectors.log"
lake env lean --trust=0 --tstack=400000 tests/runner/lean/ExpectedKzgVerifyKzgProofStandard.lean > "$output/kzg-verify-kzg-proof-statement.log"
lake env lean --trust=0 --tstack=400000 tests/runner/lean/CheckKzgVerifyKzgProof.lean > "$output/kzg-verify-kzg-proof-axioms.log"
python3 -I tests/runner/replay_audited_proofs.py Proofs.KzgVerifyKzgProofEqual "$output/kzg-verify-kzg-proof-axioms.log" \
    --lean-thread-stack-kb 400000 \
    --isa-module ARM64 Proofs.KzgVerifyKzgProof.ARMEqual \
    --isa-module X86_64 Proofs.KzgVerifyKzgProof.X86Equal \
    --isa-module RISCV64 Proofs.KzgVerifyKzgProof.RISCVEqual > "$output/kzg-verify-kzg-proof-kernel.log" 2>&1
{
    lake env lean --trust=0 --tstack=400000 --run tests/runner/lean/ReplayEqual.lean Proofs.KzgVerifyKzgProof.ARMInvocation \
        Crypto.Kzg.VerifyKzgProof.ARM64.Stages.Call.realize
    lake env lean --trust=0 --tstack=400000 --run tests/runner/lean/ReplayEqual.lean Proofs.KzgFrPow.ARMFPCR \
        Crypto.Kzg.FrPow.ARM64.FramedSchedule.preservesFPCR
} > "$output/kzg-verify-kzg-proof-fpcr-kernel.log" 2>&1
python3 -I tests/runner/test_kzg_verify_kzg_proof_linked_images.py --build "$build" > "$output/kzg-verify-kzg-proof-mutations.log"
tests/runner/check_kzg_verify_kzg_proof_native.sh
python3 -I tests/runner/hmac_equal.py report --kzg-verify-kzg-proof --build "$build" --evidence "$output"
