#!/bin/sh
# Replay the entry, rejected-key return and nonce decisions, including two-run traces.
set -eu
cd "$(dirname "$0")/../.."
output=${ASM_CRYPTO_BUILD:-build}/verification/secp256k1
mkdir -p "$output"
ulimit -s 524288
root=Proofs.Secp256k1Sign
lake build "+$root.ARMPair:olean" "+$root.X86Grants:olean" "+$root.RISCVGrants:olean"
lake env lean --tstack=400000 tests/runner/lean/CheckSecp256k1SignGates.lean >"$output/gates-axioms.log"
for name in ARMPair X86Grants RISCVGrants; do
    lake env leanchecker "$root.$name"
done
python3 -I tests/runner/replay_audited_proofs.py "$root.ARMPair" "$output/gates-axioms.log" \
    --lean-thread-stack-kb 400000 \
    --isa-module ARM64 "$root.ARMPair" --isa-module X86_64 "$root.X86Grants" \
    --isa-module RISCV64 "$root.RISCVGrants"
