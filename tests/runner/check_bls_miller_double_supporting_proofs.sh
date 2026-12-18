#!/bin/sh
# Run with the pinned Lean toolchain and all thirteen artifact profiles.
set -eu
cd "$(dirname "$0")/../.."
build=${ASM_CRYPTO_BUILD:-build}
output=${ASM_CRYPTO_VERIFICATION_OUTPUT:-"$build/verification"}
export ASM_CRYPTO_BUILD="$build" ASM_CRYPTO_VERIFICATION_OUTPUT="$output"
mkdir -p "$output"
ulimit -s 524288
rm -f "$output/bls-miller-double-status.json" "$output/checked-equal-bls-miller-double.json"
python3 -I tests/runner/check_lean_dependencies.py > "$output/bls-miller-double-dependencies.json"
python3 -I tests/runner/check_bls_miller_linked_images.py --step double --build "$build" > "$output/bls-miller-double-artifacts.json"
lake build +Proofs.BlsMillerDoubleEqual:olean +Proofs.SailClaimAudit:olean
lake env lean --trust=0 --tstack=400000 tests/runner/lean/BlsMillerDoubleVectors.lean > "$output/bls-miller-double-vectors.log"
lake env lean --trust=0 --tstack=400000 tests/runner/lean/ExpectedBlsMillerDoubleStandard.lean > "$output/bls-miller-double-statement.log"
lake env lean --trust=0 --tstack=400000 tests/runner/lean/CheckBlsMillerDouble.lean > "$output/bls-miller-double-axioms.log"
python3 -I tests/runner/replay_audited_proofs.py Proofs.BlsMillerDoubleEqual "$output/bls-miller-double-axioms.log" \
    --lean-thread-stack-kb 400000 \
    --isa-module ARM64 Proofs.BlsMillerDouble.ARMEqual \
    --isa-module X86_64 Proofs.BlsMillerDouble.X86Equal \
    --isa-module RISCV64 Proofs.BlsMillerDouble.RISCVEqual > "$output/bls-miller-double-kernel.log" 2>&1
{
    lake env lean --trust=0 --tstack=400000 --run tests/runner/lean/ReplayEqual.lean Proofs.BlsMiller.ARMFPCR \
        Crypto.BlsMiller.ARM64.scheduledFPCR
    lake env lean --trust=0 --tstack=400000 --run tests/runner/lean/ReplayEqual.lean Proofs.BlsMiller.ARMFPCR \
        Crypto.BlsMiller.ARM64.FramedSchedule.preservesFPCR
} > "$output/bls-miller-double-fpcr-kernel.log" 2>&1
python3 -I tests/runner/test_bls_miller_linked_images.py --step double --build "$build" > "$output/bls-miller-double-mutations.log"
tests/runner/check_bls_miller_double_native.sh
python3 -I tests/runner/hmac_equal.py report --bls-miller-double --build "$build" --evidence "$output"
