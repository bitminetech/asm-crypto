#!/bin/sh
# Check the scalar and nonce decisions, including their decoded instruction traces.
set -eu
cd "$(dirname "$0")/../.."
output=${ASM_CRYPTO_BUILD:-build}/verification/secp256k1
mkdir -p "$output"
ulimit -s 524288
root=Proofs.Secp256k1Sign
lake build "+$root.ARMInput:olean" "+$root.X86Input:olean" "+$root.RISCVInput:olean"
lake env lean --tstack=400000 tests/runner/lean/CheckSecp256k1SignGates.lean >"$output/gates-axioms.log"
for name in ARMInput X86Input RISCVInput; do
    lake env leanchecker "$root.$name"
done
python3 -I tests/runner/replay_audited_proofs.py "$root.ARMInput" "$output/gates-axioms.log" \
    --lean-thread-stack-kb 400000 \
    --isa-module ARM64 "$root.ARMInput" --isa-module X86_64 "$root.X86Input" \
    --isa-module RISCV64 "$root.RISCVInput"
