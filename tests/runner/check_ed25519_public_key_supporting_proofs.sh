#!/bin/sh
set -eu
cd "$(dirname "$0")/../.."
output=build/verification
mkdir -p "$output"
rm -f "$output/ed25519-public-key-status.json" "$output/checked-equal-ed25519-public-key.json"
ulimit -s 262144
python3 -I tests/runner/check_lean_dependencies.py > "$output/ed25519-public-key-dependencies.json"
python3 -I tests/runner/test_ed25519_public_key_registration.py
lake build +Proofs.Ed25519PublicKey.AllEqual:olean +Proofs.SailClaimAudit:olean
python3 tests/runner/generate_riscv64_sail_decode.py --output lean --module-prefix Proofs.Ed25519PublicKey \
  --image ed25519-public-key-abi --check > "$output/ed25519-public-key-sail.log"
lake env lean --tstack=400000 tests/runner/lean/ExpectedEd25519PublicKey.lean > "$output/ed25519-public-key-typed.log"
lake env lean --tstack=400000 tests/runner/lean/CheckEd25519PublicKey.lean > "$output/ed25519-public-key-axioms.log"
lake env lean --tstack=400000 tests/runner/lean/CheckEd25519PublicKeyBridge.lean > "$output/ed25519-public-key-bridge-axioms.log"
python3 -I tests/runner/replay_audited_proofs.py Proofs.Ed25519PublicKey.AllEqual "$output/ed25519-public-key-axioms.log" \
  --lean-thread-stack-kb 400000 \
  --isa-module ARM64 Proofs.Ed25519PublicKey.ARM64QualifiedEqual \
  --isa-module X86_64 Proofs.Ed25519PublicKey.X86QualifiedEqual \
  --isa-module RISCV64 Proofs.Ed25519PublicKey.RISCV64QualifiedEqual > "$output/ed25519-public-key-kernel.log" 2>&1
python3 -I tests/runner/replay_audited_proofs.py Proofs.Ed25519PublicKey.ReferenceBridge \
  "$output/ed25519-public-key-bridge-axioms.log" --lean-thread-stack-kb 400000 \
  > "$output/ed25519-public-key-bridge-kernel.log" 2>&1
python3 -I tests/runner/hmac_equal.py report --ed25519-public-key
