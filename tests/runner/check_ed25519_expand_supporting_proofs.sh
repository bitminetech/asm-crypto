#!/bin/sh
set -eu
cd "$(dirname "$0")/../.."
output=build/verification
mkdir -p "$output"
ulimit -s 262144
rm -f "$output/ed25519-expand-status.json" "$output/checked-equal-ed25519-expand.json"
python3 -I tests/runner/check_lean_dependencies.py > "$output/ed25519-expand-dependencies.json"
lake build +Proofs.Ed25519Expand.AllEqual:olean +Proofs.SailClaimAudit:olean
lake env lean tests/runner/lean/ExpectedEd25519Expand.lean > "$output/ed25519-expand-typed.log"
lake env lean tests/runner/lean/CheckEd25519Expand.lean > "$output/ed25519-expand-axioms.log"
python3 -I tests/runner/replay_audited_proofs.py Proofs.Ed25519Expand.AllEqual "$output/ed25519-expand-axioms.log"   --isa-module ARM64 Proofs.Ed25519Expand.ARM64Equal   --isa-module X86_64 Proofs.Ed25519Expand.X86Equal   --isa-module RISCV64 Proofs.Ed25519Expand.RISCV64Equal > "$output/ed25519-expand-kernel.log" 2>&1
lake env lean tests/runner/lean/CheckEd25519ExpandBridge.lean > "$output/ed25519-expand-bridge-axioms.log"
python3 -I tests/runner/replay_audited_proofs.py Proofs.Ed25519Expand.ReferenceBridge   "$output/ed25519-expand-bridge-axioms.log" > "$output/ed25519-expand-bridge-kernel.log" 2>&1
python3 -I tests/runner/hmac_equal.py report --ed25519-expand
