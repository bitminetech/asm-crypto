#!/bin/sh
# Run with pinned Lean and LLVM, all thirteen linked profiles and the BLS vectors.
set -eu
cd "$(dirname "$0")/../.."
output=build/verification
mkdir -p "$output"
rm -f "$output/bls-eth-aggregate-pubkeys-status.json" "$output/checked-equal-bls-eth-aggregate-pubkeys.json"
ulimit -s 524288
python3 -I tests/runner/check_lean_dependencies.py > "$output/bls-eth-aggregate-pubkeys-dependencies.json"
lake build +Proofs.BlsEthAggregatePubkeysEqual:olean +Proofs.SailClaimAudit:olean +Proofs.BlsEthAggregatePubkeys.ARMFPCR:olean
lake env lean --tstack=400000 --trust=0 tests/runner/lean/ExpectedBlsEthAggregatePubkeys.lean > "$output/bls-eth-aggregate-pubkeys-statement.log"
lake env lean --tstack=400000 --trust=0 tests/runner/lean/BlsEthAggregatePubkeysVectors.lean > "$output/bls-eth-aggregate-pubkeys-vectors.log"
lake env lean --tstack=400000 --trust=0 tests/runner/lean/CheckBlsEthAggregatePubkeys.lean > "$output/bls-eth-aggregate-pubkeys-axioms.log"
python3 -I tests/runner/replay_audited_proofs.py Proofs.BlsEthAggregatePubkeysEqual "$output/bls-eth-aggregate-pubkeys-axioms.log" \
  --lean-thread-stack-kb 400000 \
  --isa-module ARM64 Proofs.BlsEthAggregatePubkeys.ARMEqual \
  --isa-module RISCV64 Proofs.BlsEthAggregatePubkeys.RISCVEqual \
  --isa-module X86_64 Proofs.BlsEthAggregatePubkeys.X86Equal > "$output/bls-eth-aggregate-pubkeys-kernel.log" 2>&1
lake env lean --tstack=400000 --run tests/runner/lean/ReplayEqual.lean Proofs.BlsEthAggregatePubkeys.ARMFPCR \
  Crypto.BlsEthAggregatePubkeys.ARM64.FramedSchedule.preservesFPCR Crypto.BlsEthAggregatePubkeys.ARM64.referenceWithFPCR Crypto.BlsEthAggregatePubkeys.ARM64.pairedWithFPCR > "$output/bls-eth-aggregate-pubkeys-fpcr-kernel.log" 2>&1
lake env lean --tstack=400000 --run tests/runner/lean/ReplayEqual.lean Proofs.BlsEthAggregatePubkeys.RISCVSerial \
  Crypto.BlsEthAggregatePubkeys.RISCV64.serial > "$output/bls-eth-aggregate-pubkeys-serial-kernel.log" 2>&1
python3 -I tests/runner/check_bls_eth_aggregate_pubkeys_linked_images.py > "$output/bls-eth-aggregate-pubkeys-artifacts.json"
python3 -I tests/runner/test_bls_eth_aggregate_pubkeys_linked_mutations.py > "$output/bls-eth-aggregate-pubkeys-mutations.log"
tests/runner/check_bls_eth_aggregate_pubkeys_native.sh
python3 -I tests/runner/hmac_equal.py report --bls-eth-aggregate-pubkeys
