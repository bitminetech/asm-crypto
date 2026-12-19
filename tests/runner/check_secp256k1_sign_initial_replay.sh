#!/bin/sh
# Check the signer loaded initialization paths and traces against the decoded instruction slices.
set -eu
cd "$(dirname "$0")/../.."
output=${ASM_CRYPTO_BUILD:-build}/verification/secp256k1
mkdir -p "$output"
ulimit -s 524288
root=Proofs.Secp256k1Sign
lake build "+$root.InitialReplay:olean" "+$root.ARMInitReplay:olean" "+$root.X86InitReplay:olean" "+$root.RISCVInitReplay:olean"
lake env lean --tstack=400000 tests/runner/lean/CheckSecp256k1SignInitialReplay.lean >"$output/initial_replay-axioms.log"
for name in InitialReplay ARMInitReplay X86InitReplay RISCVInitReplay; do
    lake env leanchecker "$root.$name"
done
python3 -I tests/runner/replay_audited_proofs.py "$root.InitialReplay" "$output/initial_replay-axioms.log" --lean-thread-stack-kb 400000
