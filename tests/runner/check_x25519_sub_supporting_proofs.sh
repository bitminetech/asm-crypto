#!/bin/sh
# Run with pinned Lean and the baseline and accelerated target builds.
set -eu
cd "$(dirname "$0")/../.."
output=build/verification
mkdir -p "$output"
rm -f "$output/x25519-sub-status.json" "$output/checked-equal-x25519-sub.json" \
      "$output/x25519-sub-axioms.log" "$output/x25519-sub-kernel.log"
python3 -I tests/runner/check_lean_dependencies.py > "$output/x25519-sub-dependencies.json"
python3 -I tests/runner/check_x25519_sub_linked_images.py > "$output/x25519-sub-artifacts.json"
python3 -I tests/runner/test_curve25519_sub_registration.py
lake build +Proofs.X25519SubStandardEqual:olean +Proofs.SailClaimAudit:olean
lake env lean tests/runner/lean/ExpectedX25519Sub.lean
lake env lean tests/runner/lean/X25519SubVectors.lean > "$output/x25519-sub-vectors.log"
lake env lean tests/runner/lean/CheckX25519Sub.lean > "$output/x25519-sub-axioms.log"
python3 -I tests/runner/replay_audited_proofs.py Proofs.X25519SubStandardEqual "$output/x25519-sub-axioms.log" \
    --isa-module ARM64 Proofs.X25519SubStandard.ARM64Equal \
    --isa-module X86_64 Proofs.X25519SubStandard.X86Equal \
    --isa-module RISCV64 Proofs.X25519SubStandard.RISCV64Equal > "$output/x25519-sub-kernel.log" 2>&1
python3 -I tests/runner/hmac_equal.py report --x25519-sub
