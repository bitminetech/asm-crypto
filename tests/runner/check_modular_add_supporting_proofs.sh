#!/bin/sh
set -eu
cd "$(dirname "$0")/../.."
output=build/verification
mkdir -p "$output"
lake build +Proofs.ModularAdd:olean +Proofs.SailClaimAudit:olean
lake env lean tests/runner/lean/ModularAddVectors.lean > "$output/modular-add-vectors.log"
lake env lean tests/runner/lean/CheckModularAdd.lean > "$output/modular-add-axioms.log"
lake env lean tests/runner/lean/CheckEd25519ScalarAddReference.lean > "$output/ed25519-scalar-add-reference-axioms.log"
python3 -I tests/runner/replay_audited_proofs.py Proofs.ModularAdd "$output/modular-add-axioms.log" "$output/ed25519-scalar-add-reference-axioms.log" > "$output/modular-add-kernel.log" 2>&1
for entry in p256-mod-add:Crypto.P256.ModAdd secp256k1-mod-add:Crypto.Secp256k1.ModAdd ed25519-scalar-add:Crypto.Ed25519.ScalarAdd; do
  family=${entry%%:*}
  namespace=${entry#*:}
  grep -F "AXIOMS PASS $namespace." "$output/modular-add-axioms.log" > "$output/$family-axioms.log"
  python3 -I tests/runner/hmac_equal.py report "--$family"
done
