#!/bin/sh
# Check the signer private scalar and digest preparation against the decoded instruction slices.
set -eu
cd "$(dirname "$0")/../.."
output=${ASM_CRYPTO_BUILD:-build}/verification/secp256k1
mkdir -p "$output"
ulimit -s 524288
root=Proofs.Secp256k1Sign
lake build "+$root.DigestPaths:olean" "+$root.ARMSeedScalars:olean" "+$root.X86SeedScalars:olean" "+$root.RISCVSeedScalars:olean"
lake env lean --tstack=400000 tests/runner/lean/CheckSecp256k1SignDigestPaths.lean >"$output/digest-axioms.log"
for name in DigestPaths ARMSeedScalars X86SeedScalars RISCVSeedScalars; do
    lake env leanchecker "$root.$name"
done
python3 -I tests/runner/replay_audited_proofs.py "$root.DigestPaths" "$output/digest-axioms.log" --lean-thread-stack-kb 400000
