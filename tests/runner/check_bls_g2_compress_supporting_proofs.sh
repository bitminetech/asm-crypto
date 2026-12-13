#!/bin/sh
# Run with the pinned Lean toolchain and all thirteen artifact profiles.
set -eu
cd "$(dirname "$0")/../.."
build=${ASM_CRYPTO_BUILD:-build}
output=${ASM_CRYPTO_VERIFICATION_OUTPUT:-"$build/verification"}
export ASM_CRYPTO_BUILD="$build" ASM_CRYPTO_VERIFICATION_OUTPUT="$output"
mkdir -p "$output"
ulimit -s 524288
rm -f "$output/bls-g2-compress-status.json" "$output/checked-equal-bls-g2-compress.json"
python3 -I tests/runner/check_lean_dependencies.py > "$output/bls-g2-compress-dependencies.json"
lake build +Proofs.BlsG2CompressEqual:olean +Proofs.BlsG2Compress.SailClaimAudit:olean
lake env lean --tstack=400000 tests/runner/lean/BlsG2CompressVectors.lean > "$output/bls-g2-compress-vectors.log"
lake env lean --tstack=400000 tests/runner/lean/ExpectedBlsG2CompressStandard.lean > "$output/bls-g2-compress-statement.log"
lake env lean --tstack=400000 tests/runner/lean/CheckBlsG2Compress.lean > "$output/bls-g2-compress-axioms.log"
python3 -I tests/runner/check_bls_g2_compress_linked_images.py --build "$build" > "$output/bls-g2-compress-artifacts.json"
python3 -I tests/runner/replay_audited_proofs.py Proofs.BlsG2CompressEqual "$output/bls-g2-compress-axioms.log" \
    --lean-thread-stack-kb 400000 \
    --isa-module ARM64 Proofs.BlsG2Compress.ARMEqual \
    --isa-module X86_64 Proofs.BlsG2Compress.X86Equal \
    --isa-module RISCV64 Proofs.BlsG2Compress.RISCVEqual > "$output/bls-g2-compress-kernel.log" 2>&1
{
    lake env lean --tstack=400000 --run tests/runner/lean/ReplayEqual.lean Proofs.BlsG2Compress.ARMEqual \
        Crypto.BlsG2Compress.ARM64.scheduled_fpcr
    lake env lean --tstack=400000 --run tests/runner/lean/ReplayEqual.lean Proofs.KzgFrPow.ARMFPCR \
        Crypto.Kzg.FrPow.ARM64.FramedSchedule.preservesFPCR
} > "$output/bls-g2-compress-fpcr-kernel.log" 2>&1
python3 -I tests/runner/test_bls_g2_compress_linked_images.py --build "$build" > "$output/bls-g2-compress-mutations.log"
tests/runner/check_bls_g2_compress_native.sh
python3 -I tests/runner/hmac_equal.py report --bls-g2-compress --build "$build" --evidence "$output"
