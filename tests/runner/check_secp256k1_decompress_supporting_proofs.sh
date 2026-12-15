#!/bin/sh
# Rebuild the statements for all ISAs and check the linked artifacts and Linux vectors.
set -eu
# The main thread replays the shared x86 LiftX run_power dependency.
ulimit -s 524288
cd "$(dirname "$0")/../.."
output=build/verification
mkdir -p "$output"
prefix="$output/secp256k1-decompress"
rm -f "$prefix-status.json" "$output/checked-equal-secp256k1-decompress.json"
python3 -I tests/runner/check_lean_dependencies.py > "$prefix-dependencies.json"
lake build +Proofs.Secp256k1Decompress:olean +Proofs.SailClaimAudit:olean
lake env lean --trust=0 --tstack=400000 tests/runner/lean/ExpectedSecp256k1Decompress.lean
lake env lean --tstack=400000 tests/runner/lean/CheckSecp256k1Decompress.lean > "$prefix-axioms.log"
module=Proofs.Secp256k1Decompress
python3 -I tests/runner/replay_audited_proofs.py "$module" "$prefix-axioms.log" \
  --isa-module ARM64 "$module" --isa-module RISCV64 "$module" --isa-module X86_64 "$module" \
  --lean-thread-stack-kb 400000 > "$prefix-kernel.log" 2>&1 || {
    cat "$prefix-kernel.log" >&2
    exit 1
  }
python3 -I tests/runner/check_secp256k1_projective_linked_images.py --op decompress > "$prefix-artifacts.json"
python3 -I tests/runner/test_secp256k1_decompress_callers.py > "$prefix-mutations.log"
sh tests/runner/check_secp256k1_decompress_native.sh
python3 -I tests/runner/hmac_equal.py report --secp256k1-decompress
