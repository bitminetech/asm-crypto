#!/bin/sh
set -eu
cd "$(dirname "$0")/../.."
output=build/verification
mkdir -p "$output"
rm -f "$output/ed25519-fe-mul-status.json" "$output/checked-equal-ed25519-fe-mul.json"
python3 -I tests/runner/check_lean_dependencies.py > "$output/curve25519-field-mul-dependencies.json"
python3 -I tests/runner/test_ed25519_fe_mul_registration.py
python3 -I tests/runner/test_ed25519_fe_mul_gate.py
lake build +Reference.Ed25519FeMul:olean +Proofs.Ed25519FeMul:olean +Proofs.SailClaimAudit:olean
lake env lean tests/runner/lean/Curve25519FieldMulVectors.lean > "$output/curve25519-field-mul-vectors.log"
lake env lean tests/runner/lean/CheckEd25519FeMul.lean > "$output/ed25519-fe-mul-axioms.log"
python3 -I tests/runner/replay_audited_proofs.py Proofs.Ed25519FeMul "$output/ed25519-fe-mul-axioms.log" --isa-module ARM64 Proofs.Ed25519FeMul --isa-module X86_64 Proofs.Ed25519FeMul --isa-module RISCV64 Proofs.Ed25519FeMul > "$output/ed25519-fe-mul-kernel.log" 2>&1
lake env lean tests/runner/lean/ExpectedEd25519FeMulStandard.lean
lake env lean tests/runner/lean/CheckEd25519FeMulRFC.lean > "$output/ed25519-fe-mul-rfc-axioms.log"
lake env lean --run tests/runner/lean/ReplayEqual.lean Reference.Ed25519FeMulRFC Crypto.Ed25519.FeMul.reference_value Crypto.Ed25519.FeMul.reference_rfc > "$output/ed25519-fe-mul-rfc-kernel.log" 2>&1
python3 -I tests/runner/hmac_equal.py report --ed25519-fe-mul
