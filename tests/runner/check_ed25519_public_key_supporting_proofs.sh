#!/bin/sh
set -eu
cd "$(dirname "$0")/../.."
output=build/verification
mkdir -p "$output"
rm -f "$output/ed25519-public-key-status.json" "$output/checked-equal-ed25519-public-key.json"
python3 -I tests/runner/check_lean_dependencies.py > "$output/ed25519-public-key-dependencies.json"
python3 -I tests/runner/test_ed25519_public_key_registration.py
lake build +Proofs.Ed25519PublicKey.AllEqual:olean +Proofs.SailClaimAudit:olean
lake env lean tests/runner/lean/CheckEd25519PublicKey.lean > "$output/ed25519-public-key-axioms.log"
lake env lean --run tests/runner/lean/Ed25519PublicKeyVectors.lean \
  vectors/ed25519-rfc8032.bin vectors/ed25519-generated.bin > "$output/ed25519-public-key-reference-vectors.log"
ulimit -s 262144
python3 -I tests/runner/replay_audited_proofs.py Proofs.Ed25519PublicKey.AllEqual "$output/ed25519-public-key-axioms.log" \
  --isa-module ARM64 Proofs.Ed25519PublicKey.ARM64Equal \
  --isa-module X86_64 Proofs.Ed25519PublicKey.X86Equal \
  --isa-module RISCV64 Proofs.Ed25519PublicKey.RISCV64Equal > "$output/ed25519-public-key-kernel.log" 2>&1
python3 -I tests/runner/hmac_equal.py report --ed25519-public-key
