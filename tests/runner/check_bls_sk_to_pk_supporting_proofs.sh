#!/bin/sh
# Run with pinned Lean and LLVM, all thirteen linked profiles and the BLS vectors.
set -eu
cd "$(dirname "$0")/../.."
output=build/verification
mkdir -p "$output"
rm -f "$output/bls-sk-to-pk-status.json" "$output/checked-equal-bls-sk-to-pk.json"
ulimit -s 524288
python3 -I tests/runner/check_lean_dependencies.py > "$output/bls-sk-to-pk-dependencies.json"
lake build +Proofs.BlsSkToPkEqual:olean +Proofs.BlsSkToPk.SailClaimAudit:olean +Proofs.BlsSkToPk.ARMFPCR:olean
lake env lean --tstack=400000 --trust=0 tests/runner/lean/ExpectedBlsSkToPk.lean > "$output/bls-sk-to-pk-statement.log"
lake env lean --tstack=400000 tests/runner/lean/BlsSkToPkVectors.lean > "$output/bls-sk-to-pk-vectors.log"
lake env lean --tstack=400000 tests/runner/lean/CheckBlsSkToPk.lean > "$output/bls-sk-to-pk-axioms.log"
python3 -I tests/runner/replay_audited_proofs.py Proofs.BlsSkToPkEqual "$output/bls-sk-to-pk-axioms.log" \
  --lean-thread-stack-kb 400000 \
  --isa-module ARM64 Proofs.BlsSkToPk.ARMEqual \
  --isa-module RISCV64 Proofs.BlsSkToPk.RISCVEqual \
  --isa-module X86_64 Proofs.BlsSkToPkEqual > "$output/bls-sk-to-pk-kernel.log" 2>&1
lake env lean --tstack=400000 --run tests/runner/lean/ReplayEqual.lean Proofs.BlsSkToPk.ARMFPCR \
  Crypto.BlsSkToPk.ARM64.FramedSchedule.preservesFPCR Crypto.BlsSkToPk.ARM64.referenceWithFPCR Crypto.BlsSkToPk.ARM64.pairedWithFPCR > "$output/bls-sk-to-pk-fpcr-kernel.log" 2>&1
python3 -I tests/runner/check_bls_sk_to_pk_linked_images.py > "$output/bls-sk-to-pk-artifacts.json"
python3 -I tests/runner/test_bls_sk_to_pk_linked_mutations.py > "$output/bls-sk-to-pk-mutations.log"
tests/runner/check_bls_sk_to_pk_native.sh
python3 -I tests/runner/hmac_equal.py report --bls-sk-to-pk
