#!/bin/sh
# Run with pinned Lean and LLVM, all thirteen linked profiles and the P-256 vectors.
set -eu
cd "$(dirname "$0")/../.."
output=build/verification
mkdir -p "$output"
rm -f "$output/p256-ecdh-status.json" "$output/checked-equal-p256-ecdh.json"
ulimit -s 524288
python3 -I tests/runner/check_lean_dependencies.py > "$output/p256-ecdh-dependencies.json"
lake build +Proofs.P256ECDHEqual:olean +Proofs.SailClaimAudit:olean
lake env lean --tstack=400000 --trust=0 tests/runner/lean/ExpectedP256ECDH.lean > "$output/p256-ecdh-statement.log"
lake env lean --tstack=400000 --trust=0 tests/runner/lean/P256ECDHVectors.lean > "$output/p256-ecdh-vectors.log"
lake env lean --tstack=400000 --trust=0 tests/runner/lean/CheckP256ECDH.lean > "$output/p256-ecdh-axioms.log"
lake env leanchecker --fresh Proofs.P256ECDHEqual
python3 -I tests/runner/replay_audited_proofs.py Proofs.P256ECDHEqual "$output/p256-ecdh-axioms.log" \
  --lean-thread-stack-kb 400000 \
  --isa-module ARM64 Proofs.P256ECDH.ARMEqual \
  --isa-module RISCV64 Proofs.P256ECDH.RISCVEqual \
  --isa-module X86_64 Proofs.P256ECDH.X86Equal > "$output/p256-ecdh-kernel.log" 2>&1
lake env lean --tstack=400000 --run tests/runner/lean/ReplayEqual.lean Proofs.P256ECDH.ARMFPCR \
  Crypto.P256.ECDH.ARM64.FramedSchedule.preservesFPCR > "$output/p256-ecdh-fpcr-kernel.log" 2>&1
python3 -I tests/runner/check_p256_ecdh_linked_images.py > "$output/p256-ecdh-artifacts.json"
python3 -I tests/runner/test_p256_ecdh_linked_images.py > "$output/p256-ecdh-mutations.log"
lake env lean --run tests/runner/lean/GenerateP256ECDH.lean > "$output/p256-ecdh-inputs.txt"
tests/runner/check_p256_ecdh_native.sh
python3 -I tests/runner/check_p256_key_trace.py --operation ecdh > "$output/p256-ecdh-trace.log"
python3 -I tests/runner/hmac_equal.py report --p256-ecdh
