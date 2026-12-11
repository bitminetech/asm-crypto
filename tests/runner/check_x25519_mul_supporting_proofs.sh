#!/bin/sh
# Run with pinned Lean and the baseline and accelerated target builds.
set -eu
cd "$(dirname "$0")/../.."
output=build/verification
mkdir -p "$output"
rm -f "$output/x25519-mul-status.json" "$output/checked-equal-x25519-mul.json" \
      "$output/x25519-mul-axioms.log" "$output/x25519-mul-kernel.log"
python3 -I tests/runner/check_lean_dependencies.py > "$output/x25519-mul-dependencies.json"
python3 -I tests/runner/check_x25519_mul_linked_images.py > "$output/x25519-mul-artifacts.json"
python3 -I tests/runner/test_x25519_mul_registration.py
python3 -I tests/runner/test_x25519_invert_registration.py
lake build +Proofs.X25519MulStandard:olean +Proofs.SailClaimAudit:olean
lake env lean tests/runner/lean/ExpectedX25519Mul.lean
lake env lean tests/runner/lean/X25519MulVectors.lean > "$output/x25519-mul-vectors.log"
lake env lean tests/runner/lean/CheckX25519Mul.lean > "$output/x25519-mul-axioms.log"
python3 -I tests/runner/replay_audited_proofs.py Proofs.X25519MulStandard "$output/x25519-mul-axioms.log" \
    --isa-module ARM64 Proofs.X25519MulStandard.ARM64Equal \
    --isa-module X86_64 Proofs.X25519MulStandard.X86Equal \
    --isa-module RISCV64 Proofs.X25519MulStandard.RISCV64Equal > "$output/x25519-mul-kernel.log" 2>&1
python3 -I tests/runner/hmac_equal.py report --x25519-mul
