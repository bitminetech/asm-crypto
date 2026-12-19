#!/bin/sh
# Run with the pinned Lean toolchain and all seven target builds.
set -eu
cd "$(dirname "$0")/../.."
output=build/verification
mkdir -p "$output"
for family in p256-mod-mul secp256k1-mod-mul; do
  rm -f "$output/$family-status.json" "$output/checked-equal-$family.json"
done
python3 -I tests/runner/check_lean_dependencies.py > "$output/p256-mod-mul-dependencies.json"
lake build +Proofs.P256ModMulEqual:olean +Proofs.Secp256k1ModMul:olean +Proofs.SailClaimAudit:olean
lake env lean tests/runner/lean/P256ModMulVectors.lean > "$output/p256-mod-mul-vectors.log"
lake env lean tests/runner/lean/CheckP256ModMul.lean > "$output/p256-mod-mul-axioms.log"
python3 -I tests/runner/check_p256_mod_mul_linked_images.py > "$output/p256-mod-mul-artifacts.json"
lake env lean tests/runner/lean/CheckSecp256k1ModMul.lean > "$output/secp256k1-mod-mul-axioms.log"
python3 -I tests/runner/check_secp256k1_mod_mul_linked_images.py > "$output/secp256k1-mod-mul-artifacts.json"
ulimit -s 524288
lake env leanchecker --fresh Proofs.P256ModMulEqual
lake build +Proofs.P256ModPow.Executable:olean +Reference.ModularAdd:olean +Reference.ModularSub:olean
prefix="$output/p256-mod-mul"
python3 -I tests/runner/check_secp256k1_mod_pow_vectors.py --curve p256 --operation mul \
    --reference-input "$prefix.bin" > "$prefix-direct.log"
lake env lean --tstack=400000 --run tests/runner/lean/P256ModPowRecords.lean mul "$prefix.bin" > "$prefix-reference.log"
python3 -I tests/runner/check_p256_mod_pow_trace.py --operation mul > "$prefix-trace.log"
lake env lean --trust=0 --tstack=400000 tests/runner/lean/ExpectedP256ModMul.lean
lake env lean --trust=0 --tstack=400000 tests/runner/lean/ExpectedSecp256k1ModMul.lean
for item in Secp256k1ModMul:secp256k1-mod-mul P256ModMulEqual:p256-mod-mul; do
  module=Proofs.${item%:*}
  prefix="$output/${item#*:}"
  python3 -I tests/runner/replay_audited_proofs.py "$module" "$prefix-axioms.log" \
    --isa-module ARM64 "$module" --isa-module RISCV64 "$module" --isa-module X86_64 "$module" \
    --lean-thread-stack-kb 400000 > "$prefix-kernel.log" 2>&1
done
python3 -I tests/runner/test_secp256k1_mod_mul_callers.py > "$output/secp256k1-mod-mul-mutations.log"
sh tests/runner/check_secp256k1_mod_mul_native.sh
for family in p256-mod-mul secp256k1-mod-mul; do
  python3 -I tests/runner/hmac_equal.py report "--$family"
done
