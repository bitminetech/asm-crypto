#!/bin/sh
# Reference and fixed-round algorithm checks only. Machine-level equal needs separate proofs.
set -eu
cd "$(dirname "$0")/../.."
output=${ASM_CRYPTO_BUILD:-build}/verification/secp256k1
mkdir -p "$output"
python3 -I tests/runner/check_secp256k1_sign_vectors.py "${SECP256K1_VECTORS:-vectors}" "$output"
module=Proofs.Secp256k1Sign.Nonce
lake build "+$module:olean" +Reference.Secp256k1Verify:olean \
    +Models.Secp256k1SignImage:olean +Models.Secp256k1VerifyImage:olean
ulimit -s 524288
lake env lean --tstack=400000 --run tests/runner/lean/Secp256k1SignVectors.lean "$output/sign.bin"
lake env lean --tstack=400000 --run tests/runner/lean/Secp256k1VerifyVectors.lean "$output/verify.bin"
lake env lean --tstack=400000 tests/runner/lean/CheckSecp256k1SignSchedule.lean >"$output/schedule-axioms.log"
lake env leanchecker "$module"
python3 -I tests/runner/replay_audited_proofs.py "$module" "$output/schedule-axioms.log" \
    --lean-thread-stack-kb 400000
