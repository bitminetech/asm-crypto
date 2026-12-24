#!/bin/sh
# Run with pinned Lean and LLVM, all thirteen linked profiles and the BLS vectors.
set -eu
cd "$(dirname "$0")/../.."
output=build/verification
mkdir -p "$output"
rm -f "$output/bls-aggregate-keys-status.json" "$output/checked-equal-bls-aggregate-keys.json"
ulimit -s 524288
python3 -I tests/runner/check_lean_dependencies.py > "$output/bls-aggregate-keys-dependencies.json"
lake build +Reference.BlsSkToPk:olean +Proofs.BlsAggregateKeysEqual:olean +Proofs.SailClaimAudit:olean +Proofs.BlsAggregateKeys.ARMFPCR:olean
lake env lean --tstack=400000 --trust=0 tests/runner/lean/ExpectedBlsAggregateKeys.lean > "$output/bls-aggregate-keys-statement.log"
lake env lean --tstack=400000 --trust=0 tests/runner/lean/BlsAggregateKeysVectors.lean > "$output/bls-aggregate-keys-vectors.log"
lake env lean --tstack=400000 --trust=0 tests/runner/lean/CheckBlsAggregateKeys.lean > "$output/bls-aggregate-keys-axioms.log"
python3 -I tests/runner/replay_audited_proofs.py Proofs.BlsAggregateKeysEqual "$output/bls-aggregate-keys-axioms.log" \
  --lean-thread-stack-kb 400000 \
  --isa-module ARM64 Proofs.BlsAggregateKeys.ARMEqual \
  --isa-module RISCV64 Proofs.BlsAggregateKeys.RISCVEqual \
  --isa-module X86_64 Proofs.BlsAggregateKeys.X86Equal > "$output/bls-aggregate-keys-kernel.log" 2>&1
lake env lean --tstack=400000 --run tests/runner/lean/ReplayEqual.lean Proofs.BlsAggregateKeys.ARMFPCR \
  Crypto.BlsAggregateKeys.ARM64.FramedSchedule.preservesFPCR Crypto.BlsAggregateKeys.ARM64.referenceWithFPCR Crypto.BlsAggregateKeys.ARM64.pairedWithFPCR > "$output/bls-aggregate-keys-fpcr-kernel.log" 2>&1
lake env lean --tstack=400000 --run tests/runner/lean/ReplayEqual.lean Proofs.BlsAggregateKeys.RISCVSerial \
  Crypto.BlsAggregateKeys.RISCV64.serial > "$output/bls-aggregate-keys-serial-kernel.log" 2>&1
python3 -I tests/runner/check_bls_aggregate_keys_linked_images.py > "$output/bls-aggregate-keys-artifacts.json"
python3 -I tests/runner/test_bls_aggregate_keys_linked_mutations.py > "$output/bls-aggregate-keys-mutations.log"
tests/runner/check_bls_aggregate_keys_native.sh
python3 -I tests/runner/hmac_equal.py report --bls-aggregate-keys
