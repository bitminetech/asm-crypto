#!/bin/sh
# Run with the pinned Lean toolchain and all thirteen artifact profiles.
set -eu
cd "$(dirname "$0")/../.."
build=${ASM_CRYPTO_BUILD:-build}
output=${ASM_CRYPTO_VERIFICATION_OUTPUT:-"$build/verification"}
export ASM_CRYPTO_BUILD="$build" ASM_CRYPTO_VERIFICATION_OUTPUT="$output"
mkdir -p "$output"
ulimit -s 524288
rm -f "$output/bls-g2-mul-status.json" "$output/checked-equal-bls-g2-mul.json"
python3 -I tests/runner/check_lean_dependencies.py > "$output/bls-g2-mul-dependencies.json"
python3 -I tests/runner/check_bls_g2_mul_linked_images.py --build "$build" > "$output/bls-g2-mul-artifacts.json"
python3 -I tests/runner/generate_bls_g2_mul_sail.py --check
lake build +Proofs.BlsG2MulEqual:olean +Proofs.SailClaimAudit:olean
lake env lean --trust=0 --tstack=400000 tests/runner/lean/BlsG2MulVectors.lean > "$output/bls-g2-mul-vectors.log"
lake env lean --trust=0 --tstack=400000 tests/runner/lean/ExpectedBlsG2MulStandard.lean > "$output/bls-g2-mul-statement.log"
lake env lean --trust=0 --tstack=400000 tests/runner/lean/CheckBlsG2Mul.lean > "$output/bls-g2-mul-axioms.log"
python3 -I tests/runner/replay_audited_proofs.py Proofs.BlsG2MulEqual "$output/bls-g2-mul-axioms.log" \
    --lean-thread-stack-kb 400000 \
    --isa-module ARM64 Proofs.BlsG2Mul.ARMEqual \
    --isa-module X86_64 Proofs.BlsG2Mul.X86StandardEqual \
    --isa-module RISCV64 Proofs.BlsG2Mul.RISCVStandardEqual > "$output/bls-g2-mul-kernel.log" 2>&1
{
    lake env lean --trust=0 --tstack=400000 --run tests/runner/lean/ReplayEqual.lean Proofs.BlsG2Mul.ARMEqual \
        Crypto.BlsG2Mul.ARM64.scheduled_fpcr
    lake env lean --trust=0 --tstack=400000 --run tests/runner/lean/ReplayEqual.lean Proofs.KzgFrPow.ARMFPCR \
        Crypto.Kzg.FrPow.ARM64.FramedSchedule.preservesFPCR
} > "$output/bls-g2-mul-fpcr-kernel.log" 2>&1
python3 -I tests/runner/test_bls_g2_mul_linked_images.py --build "$build" > "$output/bls-g2-mul-mutations.log"
tests/runner/check_bls_g2_mul_native.sh
python3 -I tests/runner/hmac_equal.py report --bls-g2-mul --build "$build" --evidence "$output"
