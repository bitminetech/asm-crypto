#!/bin/sh
# Check the signer scalar arguments against the decoded instruction slices.
set -eu
cd "$(dirname "$0")/../.."
output=${ASM_CRYPTO_BUILD:-build}/verification/secp256k1
mkdir -p "$output"
ulimit -s 524288
root=Proofs.Secp256k1Sign
lake build "+$root.ArgumentPaths:olean" "+$root.ARMArgReplay:olean" "+$root.X86ArgReplay:olean" "+$root.RISCVArgReplay:olean"
lake env lean --tstack=400000 tests/runner/lean/CheckSecp256k1SignArgumentPaths.lean >"$output/args-axioms.log"
for name in ArgumentPaths ARMArgReplay X86ArgReplay RISCVArgReplay; do
    lake env leanchecker "$root.$name"
done
python3 -I tests/runner/replay_audited_proofs.py "$root.ArgumentPaths" "$output/args-axioms.log" --lean-thread-stack-kb 400000
