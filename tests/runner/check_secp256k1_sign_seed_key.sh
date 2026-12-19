#!/bin/sh
# Check the signer key bytes in the nonce seed against the decoded instruction slices.
set -eu
cd "$(dirname "$0")/../.."
output=${ASM_CRYPTO_BUILD:-build}/verification/secp256k1
mkdir -p "$output"
ulimit -s 524288
root=Proofs.Secp256k1Sign
lake build "+$root.KeyPaths:olean" "+$root.ARMKeyCopy:olean" "+$root.X86KeyCopy:olean" "+$root.RISCVKeyReplay:olean"
lake env lean --tstack=400000 tests/runner/lean/CheckSecp256k1SignKeyPaths.lean >"$output/seed_key-axioms.log"
for name in KeyPaths ARMKeyCopy X86KeyCopy RISCVKeyReplay; do
    lake env leanchecker "$root.$name"
done
python3 -I tests/runner/replay_audited_proofs.py "$root.KeyPaths" "$output/seed_key-axioms.log" --lean-thread-stack-kb 400000
