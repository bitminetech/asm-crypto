#!/bin/sh
set -eu
cd "$(dirname "$0")/../.."
output=build/verification
mkdir -p "$output"
rm -f "$output/x25519-status.json" "$output/checked-equal-x25519.json" \
  "$output/x25519-axioms.log" "$output/x25519-kernel.log" "$output/x25519-reference-vectors.log"
python3 -I tests/runner/check_lean_dependencies.py > "$output/x25519-dependencies.json"
python3 -I tests/runner/check_x25519_linked_images.py > "$output/x25519-artifacts.json"
python3 -I tests/runner/test_x25519_registration.py
lake build +Proofs.X25519.AllEqual:olean +Proofs.SailClaimAudit:olean
lake env lean tests/runner/lean/ExpectedX25519.lean
lake env lean tests/runner/lean/CheckX25519.lean > "$output/x25519-axioms.log"
lake env lean --run tests/runner/lean/X25519Vectors.lean \
  vectors/x25519-rfc.bin vectors/x25519-wycheproof.bin vectors/x25519-generated.bin > "$output/x25519-reference-vectors.log"
python3 -I tests/runner/replay_audited_proofs.py Proofs.X25519.AllEqual "$output/x25519-axioms.log" \
  --isa-module ARM64 Proofs.X25519.ARM64Equal \
  --isa-module X86_64 Proofs.X25519.X86Equal \
  --isa-module RISCV64 Proofs.X25519.RISCV64Equal > "$output/x25519-kernel.log" 2>&1
python3 -I tests/runner/hmac_equal.py report --x25519
