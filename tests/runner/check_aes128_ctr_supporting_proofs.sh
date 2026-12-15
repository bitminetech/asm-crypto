#!/bin/sh
# Run with the pinned Lean toolchain, all seven target builds and the generated vectors.
set -eu
ulimit -s 524288
cd "$(dirname "$0")/../.."
vectors=${1:?AES-128-CTR vector directory is required}
output=build/verification
mkdir -p "$output"
rm -f "$output/aes128-ctr-status.json" "$output/checked-equal-aes128-ctr.json"
rm -f "$output/aes128-core-status.json" "$output/checked-equal-aes128-core.json"
python3 -I tests/runner/check_lean_dependencies.py > "$output/aes128-ctr-dependencies.json"
lake build +Proofs.AES128CTR:olean +Proofs.AES128Core:olean +Proofs.SailClaimAudit:olean
lake env lean --run tests/runner/lean/AES128CTRVectors.lean \
  "$vectors/aes-kat.bin" "$vectors/aes-ctr-generated.bin" > "$output/aes128-ctr-vectors.log"
{
  lake env lean tests/runner/lean/AES128BitsliceVectors.lean
  lake env lean tests/runner/lean/AES128MixVectors.lean
  lake env lean --run tests/runner/lean/AES128SboxVectors.lean
} > "$output/aes128-core-vectors.log"
lake env lean tests/runner/lean/CheckAES128CTR.lean > "$output/aes128-ctr-axioms.log"
lake env lean tests/runner/lean/CheckAES128Core.lean > "$output/aes128-core-axioms.log"
echo "Replaying AES-128-CTR and AES-128 core statements and their dependencies in a fresh kernel"
python3 -I tests/runner/replay_audited_proofs.py --lean-thread-stack-kb 400000 Proofs.AES128Core "$output/aes128-ctr-axioms.log" "$output/aes128-core-axioms.log" > "$output/aes128-ctr-kernel.log" 2>&1
python3 -I tests/runner/hmac_equal.py report --ctr
python3 -I tests/runner/hmac_equal.py report --aes-core
