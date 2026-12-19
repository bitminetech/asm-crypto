#!/bin/sh
# Check the scalar and nonce decisions, including their decoded instruction traces.
set -eu
cd "$(dirname "$0")/../.."
output=${ASM_CRYPTO_BUILD:-build}/verification/secp256k1
mkdir -p "$output"
ulimit -s 524288
root=Proofs.Secp256k1Sign
lake build "+$root.ARMTrace:olean" "+$root.X86Select:olean" "+$root.RISCVNonce:olean"
lake env lean --tstack=400000 tests/runner/lean/CheckSecp256k1SignGates.lean >"$output/gates-axioms.log"
for name in ARMTrace X86Select RISCVNonce; do
    lake env leanchecker "$root.$name"
done
python3 -I tests/runner/replay_audited_proofs.py "$root.ARMTrace" "$output/gates-axioms.log" \
    --lean-thread-stack-kb 400000 \
    --isa-module ARM64 "$root.ARMTrace" --isa-module X86_64 "$root.X86Select" \
    --isa-module RISCV64 "$root.RISCVNonce"
