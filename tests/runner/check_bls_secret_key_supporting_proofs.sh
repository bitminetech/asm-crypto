#!/bin/sh
# Run with the pinned Lean toolchain and all seven target builds.
set -eu
cd "$(dirname "$0")/../.."
output=build/verification
mkdir -p "$output"
rm -f "$output/bls-secret-key-status.json" "$output/checked-equal-bls-secret-key.json"
python3 -I tests/runner/check_lean_dependencies.py > "$output/bls-secret-key-dependencies.json"
lake build +Proofs.BlsSecretKey:olean +Proofs.SailClaimAudit:olean
lake env lean tests/runner/lean/BlsSecretKeyVectors.lean > "$output/bls-secret-key-vectors.log"
lake env lean tests/runner/lean/CheckBlsSecretKey.lean > "$output/bls-secret-key-axioms.log"
python3 -I tests/runner/check_bls_secret_key_linked_images.py > "$output/bls-secret-key-artifacts.json"
python3 -I tests/runner/replay_audited_proofs.py Proofs.BlsSecretKey "$output/bls-secret-key-axioms.log" \
  --isa-module ARM64 Proofs.BlsSecretKey.ARMEqual \
  --isa-module X86_64 Proofs.BlsSecretKey.X86Equal \
  --isa-module RISCV64 Proofs.BlsSecretKey.RISCVEqual > "$output/bls-secret-key-kernel.log" 2>&1
python3 -I tests/runner/hmac_equal.py report --bls-secret-key
