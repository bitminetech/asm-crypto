#!/bin/sh
# Run with the pinned Lean toolchain and all thirteen linked profiles.
set -eu
cd "$(dirname "$0")/../.."
output=build/verification
mkdir -p "$output"
rm -f "$output/kzg-bit-reversal-status.json" "$output/checked-equal-kzg-bit-reversal.json"
python3 -I tests/runner/check_lean_dependencies.py > "$output/kzg-bit-reversal-dependencies.json"
python3 -I tests/runner/generate_riscv64_sail_decode.py --image kzg-bit-reversal --output lean --module-prefix Proofs.RISCV64.Generated --check
lake build +Proofs.KzgBitReversalEqual:olean +Proofs.SailClaimAudit:olean
lake env lean --tstack=400000 tests/runner/lean/ExpectedKzgBitReversal.lean > "$output/kzg-bit-reversal-typed.log"
lake env lean tests/runner/lean/KzgBitReversalVectors.lean > "$output/kzg-bit-reversal-vectors.log"
lake env lean tests/runner/lean/CheckKzgBitReversal.lean > "$output/kzg-bit-reversal-axioms.log"
python3 -I tests/runner/check_kzg_bit_reversal_linked_images.py > "$output/kzg-bit-reversal-artifacts.json"
python3 -I tests/runner/replay_audited_proofs.py Proofs.KzgBitReversalEqual "$output/kzg-bit-reversal-axioms.log" \
  --isa-module ARM64 Proofs.KzgBitReversal.ARM64Equal \
  --isa-module X86_64 Proofs.KzgBitReversal.X86Equal \
  --isa-module RISCV64 Proofs.KzgBitReversal.RISCV64Equal \
  --lean-thread-stack-kb 400000 > "$output/kzg-bit-reversal-kernel.log" 2>&1
lake env lean tests/runner/lean/CheckKzgBitReversalBridge.lean > "$output/kzg-bit-reversal-bridge-axioms.log"
python3 -I tests/runner/replay_audited_proofs.py Proofs.KzgBitReversal.EthLib "$output/kzg-bit-reversal-bridge-axioms.log" > "$output/kzg-bit-reversal-bridge-kernel.log" 2>&1
python3 -I tests/runner/hmac_equal.py report --kzg-bit-reversal
