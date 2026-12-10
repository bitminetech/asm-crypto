#!/bin/sh
# Check the Ed25519 scalar reduction across thirteen linked build profiles.
set -eu
cd "$(dirname "$0")/../.."
output=build/verification
mkdir -p "$output"
rm -f "$output/ed25519-scalar-reduce-status.json" "$output/checked-equal-ed25519-scalar-reduce.json"
python3 -I tests/runner/check_lean_dependencies.py > "$output/ed25519-scalar-reduce-dependencies.json"
lake build +Reference.Ed25519ScalarReduceRFC:olean +Proofs.Ed25519ScalarReduceEqual:olean +Proofs.SailClaimAudit:olean
lake env lean --tstack=400000 tests/runner/lean/CheckEd25519ScalarReduceRFC.lean > "$output/ed25519-scalar-reduce-rfc-axioms.log"
lake env lean --tstack=400000 tests/runner/lean/Ed25519ScalarReduceVectors.lean > "$output/ed25519-scalar-reduce-vectors.log"
lake env lean --tstack=400000 tests/runner/lean/CheckEd25519ScalarReduce.lean > "$output/ed25519-scalar-reduce-axioms.log"
lake env lean --tstack=400000 --run tests/runner/lean/ReplayEqual.lean Reference.Ed25519ScalarReduceRFC \
  Crypto.Ed25519.ScalarReduce.order_eq_rfc Crypto.Ed25519.ScalarReduce.reference_eq_rfc > "$output/ed25519-scalar-reduce-rfc-kernel.log" 2>&1
python3 -I tests/runner/check_ed25519_scalar_reduce_linked_images.py > "$output/ed25519-scalar-reduce-artifacts.json"
ulimit -s 262144
python3 -I tests/runner/replay_audited_proofs.py Proofs.Ed25519ScalarReduceEqual "$output/ed25519-scalar-reduce-axioms.log" \
  --isa-module ARM64 Proofs.Ed25519ScalarReduce.ARMEqual \
  --isa-module X86_64 Proofs.Ed25519ScalarReduce.X86Ambient \
  --isa-module RISCV64 Proofs.Ed25519ScalarReduce.RISCVEqual > "$output/ed25519-scalar-reduce-kernel.log" 2>&1
python3 -I tests/runner/hmac_equal.py report --ed25519-scalar-reduce
