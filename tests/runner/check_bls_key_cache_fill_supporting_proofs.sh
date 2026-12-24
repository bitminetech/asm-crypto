#!/bin/sh
# Run with pinned Lean and LLVM, all thirteen linked profiles and the BLS vectors.
set -eu
cd "$(dirname "$0")/../.."
output=build/verification
mkdir -p "$output"
rm -f "$output/bls-key-cache-fill-status.json" "$output/checked-equal-bls-key-cache-fill.json"
ulimit -s 524288
python3 -I tests/runner/check_lean_dependencies.py > "$output/bls-key-cache-fill-dependencies.json"
lake build +Reference.BlsSkToPk:olean +Proofs.BlsKeyCacheFillEqual:olean +Proofs.SailClaimAudit:olean +Proofs.BlsKeyCacheFill.ARMFPCR:olean
lake env lean --tstack=400000 --trust=0 tests/runner/lean/ExpectedBlsKeyCacheFill.lean > "$output/bls-key-cache-fill-statement.log"
lake env lean --tstack=400000 --trust=0 tests/runner/lean/BlsKeyCacheFillVectors.lean > "$output/bls-key-cache-fill-vectors.log"
lake env lean --tstack=400000 --trust=0 tests/runner/lean/CheckBlsKeyCacheFill.lean > "$output/bls-key-cache-fill-axioms.log"
python3 -I tests/runner/replay_audited_proofs.py Proofs.BlsKeyCacheFillEqual "$output/bls-key-cache-fill-axioms.log" \
  --lean-thread-stack-kb 400000 \
  --isa-module ARM64 Proofs.BlsKeyCacheFill.ARMEqual \
  --isa-module RISCV64 Proofs.BlsKeyCacheFill.RISCVEqual \
  --isa-module X86_64 Proofs.BlsKeyCacheFill.X86Equal > "$output/bls-key-cache-fill-kernel.log" 2>&1
lake env lean --tstack=400000 --run tests/runner/lean/ReplayEqual.lean Proofs.BlsKeyCacheFill.ARMFPCR \
  Crypto.BlsKeyCacheFill.ARM64.FramedSchedule.preservesFPCR Crypto.BlsKeyCacheFill.ARM64.referenceWithFPCR Crypto.BlsKeyCacheFill.ARM64.pairedWithFPCR > "$output/bls-key-cache-fill-fpcr-kernel.log" 2>&1
lake env lean --tstack=400000 --run tests/runner/lean/ReplayEqual.lean Proofs.BlsKeyCacheFill.RISCVSerial \
  Crypto.BlsKeyCacheFill.RISCV64.serial > "$output/bls-key-cache-fill-serial-kernel.log" 2>&1
python3 -I tests/runner/check_bls_key_cache_fill_linked_images.py > "$output/bls-key-cache-fill-artifacts.json"
python3 -I tests/runner/test_bls_key_cache_fill_linked_mutations.py > "$output/bls-key-cache-fill-mutations.log"
tests/runner/check_bls_key_cache_fill_native.sh
python3 -I tests/runner/hmac_equal.py report --bls-key-cache-fill
