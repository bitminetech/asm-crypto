#!/bin/sh
# Decode all instruction images and check branch, call and return locations.
set -eu
cd "$(dirname "$0")/../.."
build=${ASM_CRYPTO_BUILD:-build}
output="$build/verification/secp256k1"
mkdir -p "$output"
python3 -IB tests/runner/check_secp256k1_sign_linked_images.py --build "$build" --mutations >"$output/linked.json"
module=Proofs.Secp256k1Sign.Code
lake build "+$module:olean"
ulimit -s 1048576
lake env lean --tstack=800000 tests/runner/lean/CheckSecp256k1ECDSACode.lean >"$output/code-axioms.log"
lake env leanchecker "$module"
python3 -I tests/runner/replay_audited_proofs.py "$module" "$output/code-axioms.log" \
    --lean-thread-stack-kb 800000
