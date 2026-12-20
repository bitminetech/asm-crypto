#!/bin/sh
# Rebuild and replay the all-input claims, then bind each profile and exercise the ABI.
set -eu
cd "$(dirname "$0")/../.."
build=${ASM_CRYPTO_BUILD:-build}
output="$build/verification"
mkdir -p "$output"
prefix="$output/p256-verify"
rm -f "$prefix-status.json" "$output/checked-equal-p256-verify.json"
ulimit -s 524288
python3 -I tests/runner/check_lean_dependencies.py > "$prefix-dependencies.json"
module=Proofs.P256Verify
lake build "+$module:olean" +Proofs.SailClaimAudit:olean
lake env lean --trust=0 --tstack=400000 tests/runner/lean/ExpectedP256Verify.lean
lake env lean --trust=0 --tstack=400000 tests/runner/lean/CheckP256Verify.lean > "$prefix-axioms.log"
lake env leanchecker --fresh "$module"
python3 -I tests/runner/replay_audited_proofs.py "$module" "$prefix-axioms.log" \
    --isa-module ARM64 "$module.ARMEqual" --isa-module RISCV64 "$module.RISCVEqual" \
    --isa-module X86_64 "$module.X86Equal" --lean-thread-stack-kb 400000 > "$prefix-kernel.log"
python3 -I tests/runner/check_p256_sign_linked_images.py --build "$build" --mutations > "$prefix-artifacts.json"
python3 -I tests/runner/test_p256_sign_callers.py "$build" --operation verify > "$prefix-mutations.log"
python3 -I tests/runner/check_p256_sign_vectors.py "${P256_VECTORS:-vectors}" "$output/p256"
lake env lean --trust=0 --tstack=400000 --run tests/runner/lean/P256VerifyVectors.lean \
    "$output/p256/verify.bin" > "$prefix-reference.log"
sh tests/runner/check_p256_sign_trace.sh > "$prefix-trace.log"
python3 -I tests/runner/hmac_equal.py report --p256-verify --build "$build"
