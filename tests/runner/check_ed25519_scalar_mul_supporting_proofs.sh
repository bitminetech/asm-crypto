#!/bin/sh
# Check the Ed25519 scalar Montgomery multiplier on all thirteen linked profiles.
set -eu
cd "$(dirname "$0")/../.."
output=build/verification
mkdir -p "$output"
rm -f "$output/ed25519-scalar-mul-status.json" "$output/checked-equal-ed25519-scalar-mul.json"
python3 -I tests/runner/check_lean_dependencies.py > "$output/ed25519-scalar-mul-dependencies.json"
lake build +Proofs.Ed25519ScalarMulEqual:olean +Proofs.SailClaimAudit:olean
lake env lean --tstack=400000 tests/runner/lean/CheckEd25519ScalarMulRFC.lean > "$output/ed25519-scalar-mul-rfc-axioms.log"
lake env lean --tstack=400000 --run tests/runner/lean/ReplayEqual.lean Reference.Ed25519ScalarMulRFC \
  Crypto.Ed25519.ScalarMul.generic_at_order Crypto.Ed25519.ScalarMul.rfcMontgomery_value \
  Crypto.Ed25519.ScalarMul.rfcMontgomery_reduced Crypto.Ed25519.ScalarAdd.caller_record_is_order > "$output/ed25519-scalar-mul-rfc-kernel.log" 2>&1
lake env lean tests/runner/lean/Ed25519ScalarMulVectors.lean > "$output/ed25519-scalar-mul-vectors.log"
lake env lean tests/runner/lean/CheckEd25519ScalarMul.lean > "$output/ed25519-scalar-mul-axioms.log"
python3 -I tests/runner/check_ed25519_scalar_mul_linked_images.py > "$output/ed25519-scalar-mul-artifacts.json"
ulimit -s 262144
python3 -I tests/runner/replay_audited_proofs.py Proofs.Ed25519ScalarMulEqual "$output/ed25519-scalar-mul-axioms.log" \
  --isa-module ARM64 Proofs.Ed25519ScalarMul.ARM64Ambient \
  --isa-module X86_64 Proofs.Ed25519ScalarMul.X86Ambient \
  --isa-module RISCV64 Proofs.Ed25519ScalarMul.RISCV64Ambient > "$output/ed25519-scalar-mul-kernel.log" 2>&1
python3 -I tests/runner/hmac_equal.py report --ed25519-scalar-mul
