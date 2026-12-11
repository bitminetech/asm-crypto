#!/bin/sh
set -eu
cd "$(dirname "$0")/../.."
output=build/verification
mkdir -p "$output"
ulimit -s 262144
rm -f "$output/sha512-one-shot-status.json" "$output/checked-equal-sha512-one-shot.json"
python3 -I tests/runner/check_lean_dependencies.py > "$output/sha512-one-shot-dependencies.json"
python3 -I tests/runner/test_sha512_one_shot_registration.py
lake build +Proofs.SHA512OneShot.AllEqual:olean +Proofs.SailClaimAudit:olean
lake env lean tests/runner/lean/ExpectedSHA512OneShot.lean > "$output/sha512-one-shot-typed.log"
lake env lean tests/runner/lean/CheckSHA512OneShot.lean > "$output/sha512-one-shot-axioms.log"
lake env lean --run tests/runner/lean/SHA512DigestVectors.lean \
  vectors/sha512-cavp.bin vectors/sha512-generated.bin > "$output/sha512-one-shot-reference-vectors.log"
python3 -I tests/runner/replay_audited_proofs.py Proofs.SHA512OneShot.AllEqual "$output/sha512-one-shot-axioms.log" \
  --isa-module ARM64 Proofs.SHA512OneShot.ARM64Equal \
  --isa-module X86_64 Proofs.SHA512OneShot.X86Equal \
  --isa-module RISCV64 Proofs.SHA512OneShot.RISCV64Equal > "$output/sha512-one-shot-kernel.log" 2>&1
lake env lean tests/runner/lean/CheckSHA512OneShotEthLib.lean > "$output/sha512-one-shot-ethlib-axioms.log"
python3 -I tests/runner/replay_audited_proofs.py Proofs.SHA512OneShot.EthLibDigest \
    "$output/sha512-one-shot-ethlib-axioms.log" > "$output/sha512-one-shot-ethlib-kernel.log" 2>&1
python3 -I tests/runner/hmac_equal.py report --sha512-one-shot
