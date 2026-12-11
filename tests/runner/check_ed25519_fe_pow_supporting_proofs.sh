#!/bin/sh
# Check the Ed25519 field power claim against all seven linked target builds.
set -eu
cd "$(dirname "$0")/../.."
output=build/verification
mkdir -p "$output"
rm -f "$output/ed25519-fe-pow-status.json" "$output/checked-equal-ed25519-fe-pow.json"
python3 -I tests/runner/check_lean_dependencies.py > "$output/ed25519-fe-pow-dependencies.json"
lake build +Proofs.Ed25519FePow.AllEqual:olean +Proofs.SailClaimAudit:olean
python3 tests/runner/generate_riscv64_sail_decode.py --output lean --module-prefix Proofs.RISCV64.Generated \
  --image ed25519-fe-pow --check > "$output/ed25519-fe-pow-sail.log"
lake env lean --tstack=400000 tests/runner/lean/ExpectedEd25519FePowAmbient.lean > "$output/ed25519-fe-pow-expected.log"
lake env lean tests/runner/lean/Ed25519FePowVectors.lean > "$output/ed25519-fe-pow-vectors.log"
lake env lean tests/runner/lean/CheckEd25519FePow.lean > "$output/ed25519-fe-pow-axioms.log"
python3 -I tests/runner/check_ed25519_fe_pow_linked_images.py > "$output/ed25519-fe-pow-artifacts.json"
python3 -I tests/runner/replay_audited_proofs.py Proofs.Ed25519FePow.AllEqual "$output/ed25519-fe-pow-axioms.log" \
  --isa-module ARM64 Proofs.Ed25519FePow.ARM64Equal \
  --isa-module X86_64 Proofs.Ed25519FePow.X86Equal \
  --isa-module RISCV64 Proofs.Ed25519FePow.RISCV64Equal > "$output/ed25519-fe-pow-kernel.log" 2>&1
python3 -I tests/runner/hmac_equal.py report --ed25519-fe-pow
