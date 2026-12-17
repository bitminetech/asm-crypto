#!/bin/sh
# Run with the pinned Lean toolchain and all thirteen artifact profiles.
set -eu
cd "$(dirname "$0")/../.."
build=${ASM_CRYPTO_BUILD:-build}
output=${ASM_CRYPTO_VERIFICATION_OUTPUT:-"$build/verification"}
export ASM_CRYPTO_BUILD="$build" ASM_CRYPTO_VERIFICATION_OUTPUT="$output"
mkdir -p "$output"
ulimit -s 524288
rm -f "$output/bls-g2-uncompress-status.json" "$output/checked-equal-bls-g2-uncompress.json"
python3 -I tests/runner/check_lean_dependencies.py > "$output/bls-g2-uncompress-dependencies.json"
python3 -I tests/runner/check_bls_g2_uncompress_linked_images.py --build "$build" > "$output/bls-g2-uncompress-artifacts.json"
lake build +Proofs.BlsG2UncompressEqual:olean +Proofs.SailClaimAudit:olean
lake env lean --trust=0 --tstack=400000 tests/runner/lean/BlsG2UncompressVectors.lean > "$output/bls-g2-uncompress-vectors.log"
lake env lean --trust=0 --tstack=400000 tests/runner/lean/ExpectedBlsG2Uncompress.lean > "$output/bls-g2-uncompress-statement.log"
lake env lean --trust=0 --tstack=400000 tests/runner/lean/CheckBlsG2Uncompress.lean > "$output/bls-g2-uncompress-axioms.log"
python3 -I tests/runner/replay_audited_proofs.py Proofs.BlsG2UncompressEqual "$output/bls-g2-uncompress-axioms.log" \
    --lean-thread-stack-kb 400000 \
    --isa-module ARM64 Proofs.BlsG2Uncompress.ARMImageEqual \
    --isa-module X86_64 Proofs.BlsG2Uncompress.X86ImageEqual \
    --isa-module RISCV64 Proofs.BlsG2Uncompress.RISCVImageEqual > "$output/bls-g2-uncompress-kernel.log" 2>&1
{
    lake env lean --trust=0 --tstack=400000 --run tests/runner/lean/ReplayEqual.lean Proofs.BlsG2Uncompress.ARMImageEqual \
        Crypto.BlsG2Uncompress.ARM64.scheduled_fpcr
    lake env lean --trust=0 --tstack=400000 --run tests/runner/lean/ReplayEqual.lean Proofs.KzgFrPow.ARMFPCR \
        Crypto.Kzg.FrPow.ARM64.FramedSchedule.preservesFPCR
} > "$output/bls-g2-uncompress-fpcr-kernel.log" 2>&1
python3 -I tests/runner/test_bls_g2_uncompress_linked_images.py --build "$build" \
    --artifacts "$output/bls-g2-uncompress-artifacts.json" > "$output/bls-g2-uncompress-mutations.log"
tests/runner/check_bls_g2_uncompress_native.sh
python3 -I tests/runner/hmac_equal.py report --bls-g2-uncompress --build "$build" --evidence "$output"
