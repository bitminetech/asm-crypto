#!/bin/sh
# Check the signer draw HMAC, winner and two HMAC retry updates against the decoded instruction slices.
set -eu
cd "$(dirname "$0")/../.."
output=${ASM_CRYPTO_BUILD:-build}/verification/secp256k1
mkdir -p "$output"
ulimit -s 524288
root=Proofs.Secp256k1Sign
lake build "+$root.RetryPaths:olean" "+$root.ARMRetry:olean" "+$root.X86Retry:olean" "+$root.RISCVRetry:olean"
lake env lean --tstack=400000 tests/runner/lean/CheckSecp256k1SignRetryPaths.lean >"$output/retry_paths-axioms.log"
for name in RetryPaths ARMRetry X86Retry RISCVRetry; do
    lake env leanchecker "$root.$name"
done
python3 -I tests/runner/replay_audited_proofs.py "$root.RetryPaths" "$output/retry_paths-axioms.log" --lean-thread-stack-kb 400000
