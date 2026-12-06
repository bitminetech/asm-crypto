#!/bin/sh
set -eu
cd "$(dirname "$0")/../.."
output=build/verification
mkdir -p "$output"
rm -f "$output/x25519-mul-status.json" "$output/checked-equal-x25519-mul.json" \
  "$output/ed25519-fe-mul-status.json" "$output/checked-equal-ed25519-fe-mul.json"
python3 -I tests/runner/check_lean_dependencies.py > "$output/curve25519-field-mul-dependencies.json"
python3 -I tests/runner/test_x25519_mul_registration.py
python3 -I tests/runner/test_ed25519_fe_mul_registration.py
lake build +Proofs.Ed25519FeMul:olean +Proofs.SailClaimAudit:olean
lake env lean tests/runner/lean/Curve25519FieldMulVectors.lean > "$output/curve25519-field-mul-vectors.log"
lake env lean tests/runner/lean/CheckX25519Mul.lean > "$output/x25519-mul-axioms.log"
lake env lean tests/runner/lean/CheckEd25519FeMul.lean > "$output/ed25519-fe-mul-axioms.log"
# Ed25519FeMul imports the full X25519Mul aggregate, so one fresh kernel checks both leaves.
python3 -I tests/runner/replay_audited_proofs.py Proofs.Ed25519FeMul "$output/x25519-mul-axioms.log" "$output/ed25519-fe-mul-axioms.log" > "$output/curve25519-field-mul-kernel.log" 2>&1
result=0
python3 -I tests/runner/hmac_equal.py report --x25519-mul || result=1
python3 -I tests/runner/hmac_equal.py report --ed25519-fe-mul || result=1
exit "$result"
