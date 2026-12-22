#!/bin/sh
# Check the signer initial state for signing against the decoded instruction slices.
set -eu
cd "$(dirname "$0")/../.."
output=${ASM_CRYPTO_BUILD:-build}/verification/secp256k1
mkdir -p "$output"
ulimit -s 524288
root=Proofs.Secp256k1Sign
lake build "+$root.Initialization:olean" "+$root.ARMMaterial:olean" "+$root.X86Material:olean" "+$root.RISCVMaterial:olean"
lake env lean --tstack=400000 tests/runner/lean/CheckSecp256k1SignInitialization.lean >"$output/initialization-axioms.log"
for name in Initialization ARMMaterial X86Material RISCVMaterial; do
    lake env leanchecker "$root.$name"
done
python3 -I tests/runner/replay_audited_proofs.py "$root.Initialization" "$output/initialization-axioms.log" --lean-thread-stack-kb 400000
