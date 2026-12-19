#!/bin/sh
# Check the signer call instructions against the decoded instruction slices.
set -eu
cd "$(dirname "$0")/../.."
output=${ASM_CRYPTO_BUILD:-build}/verification/secp256k1
mkdir -p "$output"
ulimit -s 524288
root=Proofs.Secp256k1Sign
lake build "+$root.CallPaths:olean" "+$root.ARMCalls:olean" "+$root.X86Calls:olean" "+$root.RISCVCalls:olean"
lake env lean --tstack=400000 tests/runner/lean/CheckSecp256k1SignCallPaths.lean >"$output/calls-axioms.log"
for name in CallPaths ARMCalls X86Calls RISCVCalls; do
    lake env leanchecker "$root.$name"
done
python3 -I tests/runner/replay_audited_proofs.py "$root.CallPaths" "$output/calls-axioms.log" --lean-thread-stack-kb 400000
