#!/bin/sh
# Check the signer arithmetic and selection steps against the decoded instruction slices.
set -eu
cd "$(dirname "$0")/../.."
output=${ASM_CRYPTO_BUILD:-build}/verification/secp256k1
mkdir -p "$output"
ulimit -s 524288
root=Proofs.Secp256k1Sign
lake build "+$root.Round:olean" "+$root.ARMReduction:olean" "+$root.X86Reduction:olean" "+$root.RISCVReduction:olean"
lake env lean --tstack=400000 tests/runner/lean/CheckSecp256k1SignRound.lean >"$output/round-axioms.log"
for name in Round ARMReduction X86Reduction RISCVReduction; do
    lake env leanchecker "$root.$name"
done
python3 -I tests/runner/replay_audited_proofs.py "$root.Round" "$output/round-axioms.log" --lean-thread-stack-kb 400000
