#!/bin/sh
# Run with the pinned Lean toolchain and all thirteen linked profiles.
set -eu
cd "$(dirname "$0")/../.."
output=build/verification
mkdir -p "$output"
rm -f "$output/keccak-256-status.json" "$output/checked-equal-keccak-256.json"
python3 -I tests/runner/check_lean_dependencies.py > "$output/keccak-256-dependencies.json"
lake build +Proofs.Keccak256:olean +Proofs.SailClaimAudit:olean
lake env lean tests/runner/lean/CheckKeccak256.lean > "$output/keccak-256-axioms.log"
echo "Replaying all three Keccak-256 statements and their dependencies in a fresh kernel"
python3 -I tests/runner/replay_audited_proofs.py Proofs.Keccak256 "$output/keccak-256-axioms.log" \
  --isa-module ARM64 Proofs.Keccak256.ARM64Equal \
  --isa-module X86_64 Proofs.Keccak256.X86Equal \
  --isa-module RISCV64 Proofs.Keccak256.RISCV64Equal > "$output/keccak-256-kernel.log" 2>&1
python3 -I tests/runner/hmac_equal.py report --keccak
