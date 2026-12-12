#!/bin/sh
# Audit the decoder's three equality roots and retain evidence for external pin validation.
set -eu
cd "$(dirname "$0")/../.."
output=build/verification
mkdir -p "$output"
rm -f "$output/ed25519-point-decode-status.json" "$output/checked-equal-ed25519-point-decode.json"
python3 -I tests/runner/check_lean_dependencies.py > "$output/ed25519-point-decode-dependencies.json"
lake build +Proofs.Ed25519PointDecode.AllEqual:olean +Proofs.SailClaimAudit:olean
python3 tests/runner/generate_riscv64_sail_decode.py --output lean --module-prefix Proofs.RISCV64.Generated \
  --image ed25519-point-decode --check > "$output/ed25519-point-decode-sail.log"
lake env lean --tstack=400000 tests/runner/lean/ExpectedEd25519PointDecode.lean > "$output/ed25519-point-decode-expected.log"
lake env lean --tstack=400000 tests/runner/lean/CheckEd25519PointDecodeEqual.lean > "$output/ed25519-point-decode-axioms.log"
python3 -I tests/runner/replay_audited_proofs.py Proofs.Ed25519PointDecode.AllEqual "$output/ed25519-point-decode-axioms.log" \
  --lean-thread-stack-kb 400000 \
  --isa-module ARM64 Proofs.Ed25519PointDecode.ARM64Equal \
  --isa-module X86_64 Proofs.Ed25519PointDecode.X86Equal \
  --isa-module RISCV64 Proofs.Ed25519PointDecode.RISCV64Equal > "$output/ed25519-point-decode-kernel.log" 2>&1
python3 -I tests/runner/hmac_equal.py report --ed25519-point-decode
