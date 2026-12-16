#!/bin/sh
# Run with the pinned Lean toolchain and all thirteen artifact profiles.
set -eu
cd "$(dirname "$0")/../.."
build=${ASM_CRYPTO_BUILD:-build}
output=${ASM_CRYPTO_VERIFICATION_OUTPUT:-"$build/verification"}
export ASM_CRYPTO_BUILD="$build" ASM_CRYPTO_VERIFICATION_OUTPUT="$output"
mkdir -p "$output"
ulimit -s 524288
rm -f "$output/bls-g2-mul-neg-x-status.json" "$output/checked-equal-bls-g2-mul-neg-x.json"
python3 -I tests/runner/check_lean_dependencies.py > "$output/bls-g2-mul-neg-x-dependencies.json"
python3 -I tests/runner/check_bls_g2_mul_neg_x_linked_images.py --build "$build" > "$output/bls-g2-mul-neg-x-artifacts.json"
python3 -I tests/runner/generate_bls_g2_mul_neg_x_sail.py --check
lake build +Proofs.BlsG2MulNegXEqual:olean +Proofs.SailClaimAudit:olean
lake env lean --trust=0 --tstack=400000 tests/runner/lean/BlsG2MulNegXVectors.lean > "$output/bls-g2-mul-neg-x-vectors.log"
lake env lean --trust=0 --tstack=400000 tests/runner/lean/ExpectedBlsG2MulNegXStandard.lean > "$output/bls-g2-mul-neg-x-statement.log"
lake env lean --trust=0 --tstack=400000 tests/runner/lean/CheckBlsG2MulNegX.lean > "$output/bls-g2-mul-neg-x-axioms.log"
python3 -I tests/runner/replay_audited_proofs.py Proofs.BlsG2MulNegXEqual "$output/bls-g2-mul-neg-x-axioms.log" \
    --lean-thread-stack-kb 400000 \
    --isa-module ARM64 Proofs.BlsG2MulNegX.ARMEqual \
    --isa-module X86_64 Proofs.BlsG2MulNegX.X86Equal \
    --isa-module RISCV64 Proofs.BlsG2MulNegX.RISCVEqual > "$output/bls-g2-mul-neg-x-kernel.log" 2>&1
{
    lake env lean --trust=0 --tstack=400000 --run tests/runner/lean/ReplayEqual.lean Proofs.BlsG2MulNegX.ARMEqual \
        Crypto.BlsG2MulNegX.ARM64.scheduled_fpcr
    lake env lean --trust=0 --tstack=400000 --run tests/runner/lean/ReplayEqual.lean Proofs.KzgFrPow.ARMFPCR \
        Crypto.Kzg.FrPow.ARM64.FramedSchedule.preservesFPCR
} > "$output/bls-g2-mul-neg-x-fpcr-kernel.log" 2>&1
python3 -I tests/runner/test_bls_g2_mul_neg_x_linked_images.py --build "$build" > "$output/bls-g2-mul-neg-x-mutations.log"
tests/runner/check_bls_g2_mul_neg_x_native.sh
python3 -I tests/runner/hmac_equal.py report --bls-g2-mul-neg-x --build "$build" --evidence "$output"
