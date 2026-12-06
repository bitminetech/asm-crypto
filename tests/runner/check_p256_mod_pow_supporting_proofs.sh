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
lake build +Proofs.P256ModPowEqual:olean +Proofs.SailClaimAudit:olean +Proofs.P256ModPow.Executable:olean
lake env lean tests/runner/lean/P256ModPowVectors.lean > "$output/p256-mod-pow-vectors.log"
lake env lean tests/runner/lean/CheckP256ModPow.lean > "$output/p256-mod-pow-axioms.log"
lake env lean tests/runner/lean/CheckSecp256k1ModPow.lean > "$output/secp256k1-mod-pow-axioms.log"
python3 -I tests/runner/check_modular_pow_linked_images.py > "$output/p256-mod-pow-artifacts.json"
python3 -I tests/runner/replay_audited_proofs.py Proofs.P256ModPowEqual "$output/p256-mod-pow-axioms.log" "$output/secp256k1-mod-pow-axioms.log" > "$output/p256-mod-pow-kernel.log" 2>&1
for family in p256-mod-pow secp256k1-mod-pow; do
  python3 -I tests/runner/hmac_equal.py report "--$family"
done
