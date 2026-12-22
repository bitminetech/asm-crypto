#!/bin/sh
# Run with the pinned Lean toolchain and all seven target builds.
set -eu
cd "$(dirname "$0")/../.."
output=build/verification
mkdir -p "$output"
for family in p256-mod-pow secp256k1-mod-pow; do
  rm -f "$output/$family-status.json" "$output/checked-equal-$family.json"
done
python3 -I tests/runner/check_lean_dependencies.py > "$output/p256-mod-pow-dependencies.json"
lake build +Proofs.P256ModPowEqual:olean +Proofs.Secp256k1ModPow:olean +Proofs.SailClaimAudit:olean +Proofs.P256ModPow.Executable:olean +Reference.ModularAdd:olean +Reference.ModularSub:olean
ulimit -s 524288
lake env lean --trust=0 --tstack=400000 tests/runner/lean/ExpectedP256ModPow.lean
lake env leanchecker --fresh Proofs.P256ModPowEqual
prefix="$output/p256-mod-pow"
python3 -I tests/runner/check_secp256k1_mod_pow_vectors.py --curve p256 \
  --reference-input "$prefix.bin" > "$prefix-direct.log"
lake env lean --tstack=400000 --run tests/runner/lean/P256ModPowRecords.lean pow "$prefix.bin" > "$prefix-reference.log"
python3 -I tests/runner/check_p256_mod_pow_trace.py > "$prefix-trace.log"
python3 -I tests/runner/test_secp256k1_mod_pow_callers.py build p256 > "$prefix-mutations.log"
lake env lean tests/runner/lean/P256ModPowVectors.lean > "$output/p256-mod-pow-vectors.log"
lake env lean tests/runner/lean/CheckP256ModPow.lean > "$output/p256-mod-pow-axioms.log"
lake env lean tests/runner/lean/CheckSecp256k1ModPow.lean > "$output/secp256k1-mod-pow-axioms.log"
python3 -I tests/runner/check_modular_pow_linked_images.py > "$output/p256-mod-pow-artifacts.json"
lake env lean --trust=0 --tstack=400000 tests/runner/lean/ExpectedSecp256k1ModPow.lean
for item in Secp256k1ModPow:secp256k1-mod-pow P256ModPowEqual:p256-mod-pow; do
  module=Proofs.${item%:*}
  prefix="$output/${item#*:}"
  python3 -I tests/runner/replay_audited_proofs.py "$module" "$prefix-axioms.log" \
    --isa-module ARM64 "$module" --isa-module RISCV64 "$module" --isa-module X86_64 "$module" \
    --lean-thread-stack-kb 400000 > "$prefix-kernel.log" 2>&1
done
python3 -I tests/runner/test_secp256k1_mod_pow_callers.py > "$output/secp256k1-mod-pow-mutations.log"
sh tests/runner/check_secp256k1_mod_pow_native.sh
for family in p256-mod-pow secp256k1-mod-pow; do
  python3 -I tests/runner/hmac_equal.py report "--$family"
done
