#!/bin/sh
# Check the signer initialization blocks against the decoded instruction slices.
set -eu
cd "$(dirname "$0")/../.."
output=${ASM_CRYPTO_BUILD:-build}/verification/secp256k1
mkdir -p "$output"
ulimit -s 524288
root=Proofs.Secp256k1Sign
lake build "+$root.SeedBlocks:olean" "+$root.ARMSeedBlock:olean" "+$root.X86SeedBlock:olean" "+$root.RISCVSeedBlock:olean"
lake env lean --tstack=400000 tests/runner/lean/CheckSecp256k1SignSeedBlocks.lean >"$output/seed_blocks-axioms.log"
for name in SeedBlocks ARMSeedBlock X86SeedBlock RISCVSeedBlock; do
    lake env leanchecker "$root.$name"
done
python3 -I tests/runner/replay_audited_proofs.py "$root.SeedBlocks" "$output/seed_blocks-axioms.log" --lean-thread-stack-kb 400000
