#!/bin/sh
# Check the signer arithmetic and selection steps against the decoded instruction slices.
set -eu
cd "$(dirname "$0")/../.."
output=${ASM_CRYPTO_BUILD:-build}/verification/secp256k1
mkdir -p "$output"
ulimit -s 524288
root=Proofs.Secp256k1Sign
lake build "+$root.Round:olean" "+$root.ARMCopyLinked:olean" "+$root.X86CopyLinked:olean" "+$root.RISCVCopyLinked:olean"
lake env lean --tstack=400000 tests/runner/lean/CheckSecp256k1SignRound.lean >"$output/round-axioms.log"
for name in Round ARMCopyLinked X86CopyLinked RISCVCopyLinked; do
    lake env leanchecker "$root.$name"
done
python3 -I tests/runner/replay_audited_proofs.py "$root.Round" "$output/round-axioms.log" --lean-thread-stack-kb 400000
