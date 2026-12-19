#!/bin/sh
# Run with the pinned Lean toolchain and all thirteen artifact profiles.
set -eu
cd "$(dirname "$0")/../.."
build=${ASM_CRYPTO_BUILD:-build}
output=${ASM_CRYPTO_VERIFICATION_OUTPUT:-"$build/verification"}
export ASM_CRYPTO_BUILD="$build" ASM_CRYPTO_VERIFICATION_OUTPUT="$output"
mkdir -p "$output"
ulimit -s 524288
rm -f "$output/bls-miller-loop-status.json" "$output/checked-equal-bls-miller-loop.json"
python3 -I tests/runner/check_lean_dependencies.py > "$output/bls-miller-loop-dependencies.json"
python3 -I tests/runner/check_bls_miller_loop_linked_images.py --build "$build" > "$output/bls-miller-loop-artifacts.json"
lake build +Proofs.BlsMillerLoopEqual:olean +Proofs.SailClaimAudit:olean
lake env lean --trust=0 --tstack=400000 tests/runner/lean/BlsMillerLoopVectors.lean > "$output/bls-miller-loop-vectors.log"
lake env lean --trust=0 --tstack=400000 tests/runner/lean/ExpectedBlsMillerLoopStandard.lean > "$output/bls-miller-loop-statement.log"
lake env lean --trust=0 --tstack=400000 tests/runner/lean/CheckBlsMillerLoop.lean > "$output/bls-miller-loop-axioms.log"
python3 -I tests/runner/replay_audited_proofs.py Proofs.BlsMillerLoopEqual "$output/bls-miller-loop-axioms.log" \
    --lean-thread-stack-kb 400000 \
    --isa-module ARM64 Proofs.BlsMillerLoop.ARMEqual \
    --isa-module X86_64 Proofs.BlsMillerLoop.X86Equal \
    --isa-module RISCV64 Proofs.BlsMillerLoop.RISCVEqual > "$output/bls-miller-loop-kernel.log" 2>&1
{
    lake env lean --trust=0 --tstack=400000 --run tests/runner/lean/ReplayEqual.lean Proofs.BlsMillerLoop.ARMInvocation \
        Crypto.BlsMillerLoop.ARM64.Call.realize
    lake env lean --trust=0 --tstack=400000 --run tests/runner/lean/ReplayEqual.lean Proofs.KzgFrPow.ARMFPCR \
        Crypto.Kzg.FrPow.ARM64.FramedSchedule.preservesFPCR
} > "$output/bls-miller-loop-fpcr-kernel.log" 2>&1
python3 -I tests/runner/test_bls_miller_loop_linked_images.py --build "$build" > "$output/bls-miller-loop-mutations.log"
tests/runner/check_bls_miller_loop_native.sh
python3 -I tests/runner/hmac_equal.py report --bls-miller-loop --build "$build" --evidence "$output"
