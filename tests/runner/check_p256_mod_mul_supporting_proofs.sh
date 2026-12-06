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
lake build +Proofs.P256ModMulEqual:olean +Proofs.SailClaimAudit:olean
lake env lean tests/runner/lean/P256ModMulVectors.lean > "$output/p256-mod-mul-vectors.log"
lake env lean tests/runner/lean/CheckP256ModMul.lean > "$output/p256-mod-mul-axioms.log"
python3 -I tests/runner/check_p256_mod_mul_linked_images.py > "$output/p256-mod-mul-artifacts.json"
lake env lean tests/runner/lean/CheckSecp256k1ModMul.lean > "$output/secp256k1-mod-mul-axioms.log"
python3 -I tests/runner/check_secp256k1_mod_mul_linked_images.py > "$output/secp256k1-mod-mul-artifacts.json"
python3 -I tests/runner/replay_audited_proofs.py Proofs.P256ModMulEqual "$output/p256-mod-mul-axioms.log" "$output/secp256k1-mod-mul-axioms.log" > "$output/p256-mod-mul-kernel.log" 2>&1
for family in p256-mod-mul secp256k1-mod-mul; do
  python3 -I tests/runner/hmac_equal.py report "--$family"
done
