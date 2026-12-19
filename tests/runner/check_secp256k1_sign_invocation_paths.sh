#!/bin/sh
# Check the signer caller loading and paired executions against the decoded instruction slices.
set -eu
cd "$(dirname "$0")/../.."
output=${ASM_CRYPTO_BUILD:-build}/verification/secp256k1
mkdir -p "$output"
ulimit -s 524288
root=Proofs.Secp256k1Sign
lake build "+$root.InvocationPaths:olean" "+$root.ARMInvocation:olean" "+$root.X86Invocation:olean" "+$root.RISCVInvocation:olean"
lake env lean --tstack=400000 tests/runner/lean/CheckSecp256k1SignInvocationPaths.lean >"$output/invocation_paths-axioms.log"
for name in InvocationPaths ARMInvocation X86Invocation RISCVInvocation; do
    lake env leanchecker "$root.$name"
done
python3 -I tests/runner/replay_audited_proofs.py "$root.InvocationPaths" "$output/invocation_paths-axioms.log" --lean-thread-stack-kb 400000
