#!/bin/sh
# Check the signer initial HMAC buffers against the decoded instruction slices.
set -eu
cd "$(dirname "$0")/../.."
output=${ASM_CRYPTO_BUILD:-build}/verification/secp256k1
mkdir -p "$output"
ulimit -s 524288
root=Proofs.Secp256k1Sign
lake build "+$root.HeaderPaths:olean" "+$root.ARMInit:olean" "+$root.X86Init:olean" "+$root.RISCVInit:olean"
lake env lean --tstack=400000 tests/runner/lean/CheckSecp256k1SignHeaderPaths.lean >"$output/seed_header-axioms.log"
for name in HeaderPaths ARMInit X86Init RISCVInit; do
    lake env leanchecker "$root.$name"
done
python3 -I tests/runner/replay_audited_proofs.py "$root.HeaderPaths" "$output/seed_header-axioms.log" --lean-thread-stack-kb 400000
