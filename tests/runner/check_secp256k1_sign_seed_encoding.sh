#!/bin/sh
# Check the signer nonce seed encoding against the decoded instruction slices.
set -eu
cd "$(dirname "$0")/../.."
output=${ASM_CRYPTO_BUILD:-build}/verification/secp256k1
mkdir -p "$output"
ulimit -s 524288
root=Proofs.Secp256k1Sign
lake build "+$root.SeedEncoding:olean" "+$root.ARMSeedWrite:olean" "+$root.X86SeedWrite:olean" "+$root.RISCVSeedWrite:olean"
lake env lean --tstack=400000 tests/runner/lean/CheckSecp256k1SignSeedEncoding.lean >"$output/seed_encoding-axioms.log"
for name in SeedEncoding ARMSeedWrite X86SeedWrite RISCVSeedWrite; do
    lake env leanchecker "$root.$name"
done
python3 -I tests/runner/replay_audited_proofs.py "$root.SeedEncoding" "$output/seed_encoding-axioms.log" --lean-thread-stack-kb 400000
