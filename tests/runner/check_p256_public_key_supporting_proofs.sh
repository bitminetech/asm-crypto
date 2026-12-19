#!/bin/sh
# Run with the pinned Lean toolchain and all seven target builds.
set -eu
cd "$(dirname "$0")/../.."
output=build/verification
mkdir -p "$output"
rm -f "$output/p256-public-key-status.json" "$output/checked-equal-p256-public-key.json" \
  "$output/p256-public-key-ethlib-axioms.log" "$output/p256-public-key-ethlib-kernel.log"
ulimit -s 1048576
python3 -I tests/runner/check_lean_dependencies.py > "$output/p256-public-key-dependencies.json"
lake build +Proofs.P256PublicKeyEqual:olean +Proofs.SailClaimAudit:olean
lake env lean --tstack=400000 --trust=0 tests/runner/lean/CheckP256PublicKeyBridge.lean > "$output/p256-public-key-bridge-axioms.log"
lake env lean --tstack=800000 --run tests/runner/lean/ReplayEqual.lean Proofs.P256PublicKey.GeneratorBridge Crypto.P256.PublicKey.derive_eq_ethlib > "$output/p256-public-key-bridge-kernel.log" 2>&1
lake env lean --tstack=400000 --trust=0 tests/runner/lean/CheckP256PublicKey.lean > "$output/p256-public-key-axioms.log"
lake env lean --tstack=400000 --trust=0 tests/runner/lean/ExpectedP256PublicKey.lean
lake env leanchecker --fresh Proofs.P256PublicKeyEqual
lake env lean --tstack=400000 --run tests/runner/lean/GenerateP256PublicKey.lean > "$output/p256-public-key-inputs.txt"
python3 -I tests/runner/check_p256_public_key_vectors.py > "$output/p256-public-key-direct.log"
python3 -I tests/runner/check_p256_key_trace.py --operation public-key > "$output/p256-public-key-trace.log"
python3 -I tests/runner/check_p256_public_key_linked_images.py --all-profiles > "$output/p256-public-key-artifacts.json"
# The linked scalar multiplication proofs require more kernel stack during empty-environment replay.
python3 -I tests/runner/replay_audited_proofs.py Proofs.P256PublicKeyEqual "$output/p256-public-key-axioms.log" \
  --lean-thread-stack-kb 800000 \
  --isa-module ARM64 Proofs.P256PublicKey.ARMEqual \
  --isa-module RISCV64 Proofs.P256PublicKey.RISCVEqual \
  --isa-module X86_64 Proofs.P256PublicKey.X86Equal > "$output/p256-public-key-kernel.log" 2>&1
python3 -I tests/runner/hmac_equal.py report --p256-public-key
