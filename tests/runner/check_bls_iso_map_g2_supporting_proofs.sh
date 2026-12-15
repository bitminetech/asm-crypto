#!/bin/sh
# Run with pinned Lean and LLVM, all thirteen linked profiles and the BLS vectors.
set -eu
cd "$(dirname "$0")/../.."
output=build/verification
mkdir -p "$output"
rm -f "$output/bls-iso-map-g2-status.json" "$output/checked-equal-bls-iso-map-g2.json"
ulimit -s 524288
python3 -I tests/runner/check_lean_dependencies.py > "$output/bls-iso-map-g2-dependencies.json"
lake build +Proofs.BlsIsoMapG2Equal:olean +Proofs.BlsIsoMapG2.SailClaimAudit:olean +Proofs.SailClaimAudit:olean
lake env lean --tstack=400000 --trust=0 tests/runner/lean/ExpectedBlsIsoMapG2.lean > "$output/bls-iso-map-g2-statement.log"
lake env lean --tstack=400000 tests/runner/lean/BlsIsoMapG2Vectors.lean > "$output/bls-iso-map-g2-vectors.log"
lake env lean --tstack=400000 tests/runner/lean/CheckBlsIsoMapG2.lean > "$output/bls-iso-map-g2-axioms.log"
python3 -I tests/runner/replay_audited_proofs.py Proofs.BlsIsoMapG2Equal "$output/bls-iso-map-g2-axioms.log" \
  --lean-thread-stack-kb 400000 \
  --isa-module ARM64 Proofs.BlsIsoMapG2.ARMAmbient \
  --isa-module RISCV64 Proofs.BlsIsoMapG2.RISCVAmbient \
  --isa-module X86_64 Proofs.BlsIsoMapG2.X86Ambient > "$output/bls-iso-map-g2-kernel.log" 2>&1
lake env lean --tstack=400000 --run tests/runner/lean/ReplayEqual.lean Proofs.BlsIsoMapG2.ARMFPCR \
  Crypto.BlsIsoMapG2.ARM64.FramedSchedule.preservesFPCR > "$output/bls-iso-map-g2-fpcr-kernel.log" 2>&1
python3 -I tests/runner/check_bls_iso_map_g2_linked_images.py > "$output/bls-iso-map-g2-artifacts.json"
python3 -I tests/runner/test_bls_iso_map_g2_linked_images.py > "$output/bls-iso-map-g2-mutations.log"
lake env lean --run tests/runner/lean/GenerateBlsIsoMapG2.lean > "$output/bls-iso-map-g2-inputs.txt"
tests/runner/check_bls_iso_map_g2_native.sh
python3 -I tests/runner/hmac_equal.py report --bls-iso-map-g2
