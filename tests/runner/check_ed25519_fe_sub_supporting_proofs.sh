#!/bin/sh
set -eu
cd "$(dirname "$0")/../.."
output=build/verification
mkdir -p "$output"
rm -f "$output/ed25519-fe-sub-status.json" "$output/checked-equal-ed25519-fe-sub.json"
python3 -I tests/runner/check_lean_dependencies.py > "$output/ed25519-fe-sub-dependencies.json"
python3 -I tests/runner/test_curve25519_sub_registration.py
python3 -I tests/runner/test_ed25519_fe_sub_gate.py
lake build +Proofs.Ed25519SubEqual:olean +Proofs.SailClaimAudit:olean
lake env lean tests/runner/lean/CheckEd25519FeSub.lean > "$output/ed25519-fe-sub-axioms.log"
python3 -I tests/runner/replay_audited_proofs.py Proofs.Ed25519SubEqual "$output/ed25519-fe-sub-axioms.log" --isa-module ARM64 Proofs.Ed25519Sub.ARM64Ambient --isa-module X86_64 Proofs.Ed25519Sub.X86Ambient --isa-module RISCV64 Proofs.Ed25519Sub.RISCV64Ambient > "$output/ed25519-fe-sub-kernel.log" 2>&1
lake env lean tests/runner/lean/CheckEd25519SubRFC.lean > "$output/ed25519-fe-sub-rfc-axioms.log"
lake env lean --run tests/runner/lean/ReplayEqual.lean Reference.Ed25519SubRFC Crypto.Ed25519.Sub.reference_value Crypto.Ed25519.Sub.reference_rfc > "$output/ed25519-fe-sub-rfc-kernel.log" 2>&1
python3 -I tests/runner/hmac_equal.py report --ed25519-fe-sub
