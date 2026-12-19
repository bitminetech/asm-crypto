#!/bin/sh
# Check the signer return paths against the decoded instruction slices.
set -eu
cd "$(dirname "$0")/../.."
output=${ASM_CRYPTO_BUILD:-build}/verification/secp256k1
mkdir -p "$output"
ulimit -s 524288
root=Proofs.Secp256k1Sign
lake build "+$root.ExitPaths:olean" "+$root.ARMSerialize:olean" "+$root.X86Serialize:olean" "+$root.RISCVReverseLoop:olean"
lake env lean --tstack=400000 tests/runner/lean/CheckSecp256k1SignExitPaths.lean >"$output/exit-axioms.log"
for name in ExitPaths ARMSerialize X86Serialize RISCVReverseLoop; do
    lake env leanchecker "$root.$name"
done
python3 -I tests/runner/replay_audited_proofs.py "$root.ExitPaths" "$output/exit-axioms.log" --lean-thread-stack-kb 400000
