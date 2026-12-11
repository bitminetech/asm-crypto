#!/bin/sh
# Run with pinned Lean and the baseline and accelerated target builds.
set -eu
cd "$(dirname "$0")/../.."
output=build/verification
mkdir -p "$output"
rm -f "$output/x25519-mul-a24-status.json" "$output/checked-equal-x25519-mul-a24.json" \
      "$output/x25519-mul-a24-axioms.log" "$output/x25519-mul-a24-kernel.log"
python3 -I tests/runner/check_lean_dependencies.py > "$output/x25519-mul-a24-dependencies.json"
python3 -I tests/runner/check_x25519_mul_a24_linked_images.py > "$output/x25519-mul-a24-artifacts.json"
python3 -I tests/runner/test_x25519_mul_a24_registration.py
lake build +Proofs.X25519MulA24:olean +Proofs.SailClaimAudit:olean
lake env lean tests/runner/lean/ExpectedX25519MulA24.lean
lake env lean tests/runner/lean/X25519MulA24Vectors.lean > "$output/x25519-mul-a24-vectors.log"
lake env lean tests/runner/lean/CheckX25519MulA24.lean > "$output/x25519-mul-a24-axioms.log"
python3 -I tests/runner/replay_audited_proofs.py Proofs.X25519MulA24 "$output/x25519-mul-a24-axioms.log" \
    --isa-module ARM64 Proofs.X25519MulA24.ARM64Equal \
    --isa-module X86_64 Proofs.X25519MulA24.X86Equal \
    --isa-module RISCV64 Proofs.X25519MulA24.RISCV64Equal > "$output/x25519-mul-a24-kernel.log" 2>&1
python3 -I tests/runner/hmac_equal.py report --x25519-mul-a24
