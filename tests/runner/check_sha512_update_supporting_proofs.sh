#!/bin/sh
set -eu
cd "$(dirname "$0")/../.."
output=build/verification
mkdir -p "$output"
rm -f "$output/sha512-update-status.json" "$output/checked-equal-sha512-update.json"
ulimit -s 262144
python3 -I tests/runner/check_lean_dependencies.py > "$output/sha512-update-dependencies.json"
python3 -I tests/runner/test_sha512_update_registration.py
lake build +Proofs.SHA512Update.AllEqual:olean +Proofs.SailClaimAudit:olean
lake env lean tests/runner/lean/ExpectedSHA512Update.lean > "$output/sha512-update-typed.log"
lake env lean tests/runner/lean/CheckSHA512Update.lean > "$output/sha512-update-axioms.log"
python3 -I tests/runner/test_sha512_update_native.py --vectors-only "$output/sha512-update.bin"
lake env lean --run tests/runner/lean/SHA512UpdateVectors.lean "$output/sha512-update.bin" > "$output/sha512-update-reference-vectors.log"
python3 -I tests/runner/replay_audited_proofs.py Proofs.SHA512Update.AllEqual "$output/sha512-update-axioms.log" \
    --isa-module ARM64 Proofs.SHA512Update.ARM64Equal \
    --isa-module X86_64 Proofs.SHA512Update.X86Equal \
    --isa-module RISCV64 Proofs.SHA512Update.RISCV64Equal > "$output/sha512-update-kernel.log" 2>&1
lake env lean tests/runner/lean/CheckSHA512UpdateEthLib.lean > "$output/sha512-update-ethlib-axioms.log"
python3 -I tests/runner/replay_audited_proofs.py Proofs.SHA512Update.EthLibUpdate \
    "$output/sha512-update-ethlib-axioms.log" > "$output/sha512-update-ethlib-kernel.log" 2>&1
python3 -I tests/runner/hmac_equal.py report --sha512-update
