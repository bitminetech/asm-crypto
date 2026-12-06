#!/bin/sh
set -eu
cd "$(dirname "$0")/../.."
output=build/verification
mkdir -p "$output"
lake build +Proofs.ModularSub:olean +Proofs.SailClaimAudit:olean
lake env lean tests/runner/lean/ModularSubVectors.lean > "$output/modular-sub-vectors.log"
lake env lean tests/runner/lean/CheckModularSub.lean > "$output/modular-sub-axioms.log"
python3 -I tests/runner/replay_audited_proofs.py Proofs.ModularSub "$output/modular-sub-axioms.log" > "$output/modular-sub-kernel.log" 2>&1
for entry in p256-mod-sub:Crypto.P256.ModSub secp256k1-mod-sub:Crypto.Secp256k1.ModSub; do
  family=${entry%%:*}
  namespace=${entry#*:}
  grep -F "AXIOMS PASS $namespace." "$output/modular-sub-axioms.log" > "$output/$family-axioms.log"
  python3 -I tests/runner/hmac_equal.py report "--$family"
done
