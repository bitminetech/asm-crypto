#!/bin/sh
set -eu
cd "$(dirname "$0")/../.."
output=build/verification
mkdir -p "$output"
rm -f "$output/sha512-final-status.json" "$output/checked-equal-sha512-final.json"
python3 -I tests/runner/check_lean_dependencies.py > "$output/sha512-final-dependencies.json"
python3 -I tests/runner/test_sha512_final_registration.py
lake build +Proofs.SHA512Final.AllEqual:olean +Proofs.SailClaimAudit:olean
lake env lean tests/runner/lean/ExpectedSHA512Final.lean > "$output/sha512-final-typed.log"
lake env lean tests/runner/lean/CheckSHA512Final.lean > "$output/sha512-final-axioms.log"
python3 -I tests/runner/generate_sha512_final_vectors.py "$output/sha512-final.bin"
lake env lean --run tests/runner/lean/SHA512FinalVectors.lean "$output/sha512-final.bin" > "$output/sha512-final-reference-vectors.log"
ulimit -s 262144
python3 -I tests/runner/replay_audited_proofs.py Proofs.SHA512Final.AllEqual "$output/sha512-final-axioms.log" \
  --isa-module ARM64 Proofs.SHA512Final.ARM64Equal \
  --isa-module X86_64 Proofs.SHA512Final.X86Equal \
  --isa-module RISCV64 Proofs.SHA512Final.RISCV64Equal > "$output/sha512-final-kernel.log" 2>&1
lake env lean tests/runner/lean/CheckSHA512FinalEthLib.lean > "$output/sha512-final-ethlib-axioms.log"
python3 -I tests/runner/replay_audited_proofs.py Proofs.SHA512Final.EthLibFinal \
  "$output/sha512-final-ethlib-axioms.log" > "$output/sha512-final-ethlib-kernel.log" 2>&1
python3 -I tests/runner/hmac_equal.py report --sha512-final
