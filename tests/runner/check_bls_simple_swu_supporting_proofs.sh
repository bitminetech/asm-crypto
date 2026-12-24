#!/bin/sh
# Run with the pinned Lean toolchain and all thirteen artifact profiles.
set -eu
cd "$(dirname "$0")/../.."
build=${ASM_CRYPTO_BUILD:-build}
output=${ASM_CRYPTO_VERIFICATION_OUTPUT:-"$build/verification"}
export ASM_CRYPTO_BUILD="$build" ASM_CRYPTO_VERIFICATION_OUTPUT="$output"
mkdir -p "$output"
ulimit -s 524288
rm -f "$output/bls-simple-swu-status.json" "$output/checked-equal-bls-simple-swu.json"
python3 -I tests/runner/check_lean_dependencies.py > "$output/bls-simple-swu-dependencies.json"
python3 -I tests/runner/check_bls_simple_swu_linked_images.py --build "$build" > "$output/bls-simple-swu-artifacts.json"
lake build +Proofs.BlsSimpleSwuEqual:olean +Proofs.SailClaimAudit:olean +Proofs.BlsSimpleSwu.ARMFPCR:olean
lake env lean --trust=0 --tstack=400000 tests/runner/lean/BlsSimpleSwuVectors.lean > "$output/bls-simple-swu-vectors.log"
lake env lean --trust=0 --tstack=400000 tests/runner/lean/ExpectedBlsSimpleSwuStandard.lean > "$output/bls-simple-swu-statement.log"
lake env lean --trust=0 --tstack=400000 tests/runner/lean/CheckBlsSimpleSwu.lean > "$output/bls-simple-swu-axioms.log"
python3 -I tests/runner/replay_audited_proofs.py Proofs.BlsSimpleSwuEqual "$output/bls-simple-swu-axioms.log" \
    --lean-thread-stack-kb 400000 \
    --isa-module ARM64 Proofs.BlsSimpleSwu.ARMEqual \
    --isa-module X86_64 Proofs.BlsSimpleSwu.X86Equal \
    --isa-module RISCV64 Proofs.BlsSimpleSwu.RISCVEqual > "$output/bls-simple-swu-kernel.log" 2>&1
{
    lake env lean --trust=0 --tstack=400000 --run tests/runner/lean/ReplayEqual.lean Proofs.BlsSimpleSwu.ARMFPCR \
        Crypto.BlsSimpleSwu.ARM64.referenceWithFPCR
    lake env lean --trust=0 --tstack=400000 --run tests/runner/lean/ReplayEqual.lean Proofs.BlsSimpleSwu.ARMFPCR \
        Crypto.BlsSimpleSwu.ARM64.FramedSchedule.preservesFPCR
} > "$output/bls-simple-swu-fpcr-kernel.log" 2>&1
python3 -I tests/runner/test_bls_simple_swu_linked_images.py --build "$build" > "$output/bls-simple-swu-mutations.log"
tests/runner/check_bls_simple_swu_native.sh
python3 -I tests/runner/hmac_equal.py report --bls-simple-swu --build "$build" --evidence "$output"
