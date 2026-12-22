#!/bin/sh
# Check the signer nonce stores and point arguments against the decoded instruction slices.
set -eu
cd "$(dirname "$0")/../.."
output=${ASM_CRYPTO_BUILD:-build}/verification/secp256k1
mkdir -p "$output"
ulimit -s 524288
root=Proofs.Secp256k1Sign
lake build "+$root.Staging:olean" "+$root.ARMStageReplay:olean" "+$root.X86StageReplay:olean" "+$root.RISCVStageReplay:olean"
lake env lean --tstack=400000 tests/runner/lean/CheckSecp256k1SignStaging.lean >"$output/staging-axioms.log"
for name in Staging ARMStageReplay X86StageReplay RISCVStageReplay; do
    lake env leanchecker "$root.$name"
done
python3 -I tests/runner/replay_audited_proofs.py "$root.Staging" "$output/staging-axioms.log" --lean-thread-stack-kb 400000
