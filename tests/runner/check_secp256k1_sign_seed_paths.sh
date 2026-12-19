#!/bin/sh
# Check the signer seed paths against the decoded instruction slices.
set -eu
cd "$(dirname "$0")/../.."
output=${ASM_CRYPTO_BUILD:-build}/verification/secp256k1
mkdir -p "$output"
ulimit -s 524288
root=Proofs.Secp256k1Sign
lake build "+$root.SeedPaths:olean" "+$root.ARMSeedPair:olean" "+$root.X86SeedPair:olean" "+$root.RISCVSeedPair:olean"
lake env lean --tstack=400000 tests/runner/lean/CheckSecp256k1SignSeedPaths.lean >"$output/seed_paths-axioms.log"
for name in SeedPaths ARMSeedPair X86SeedPair RISCVSeedPair; do
    lake env leanchecker "$root.$name"
done
python3 -I tests/runner/replay_audited_proofs.py "$root.SeedPaths" "$output/seed_paths-axioms.log" --lean-thread-stack-kb 400000
