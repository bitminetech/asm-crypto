#!/bin/sh
# Run with pinned Lean, LLVM and all 13 linked build profiles.
set -eu
cd "$(dirname "$0")/../.."
out=build/verification
mkdir -p "$out"
name=bls-fp-sub-standard
rm -f "$out/$name-status.json" "$out/checked-equal-$name.json"
python3 -I tests/runner/check_lean_dependencies.py > "$out/$name-dependencies.json"
python3 -I tests/runner/prepare_riscv64_sail_profile.py --check
python3 -I tests/runner/generate_riscv64_sail_decode.py --output lean --module-prefix Proofs.RISCV64.Generated --image "$name" --check
lake build +Proofs.BlsFpSubStandardEqual:olean +Proofs.SailClaimAudit:olean
lake env lean --tstack=400000 tests/runner/lean/BlsFpSubVectors.lean > "$out/$name-vectors.log"
lake env lean --tstack=400000 tests/runner/lean/ExpectedBlsFpSubStandardAmbient.lean
lake env lean --tstack=400000 tests/runner/lean/CheckBlsFpSubStandard.lean > "$out/$name-axioms.log"
python3 -I tests/runner/check_bls_fp_sub_standard_linked_images.py > "$out/$name-artifacts.json"
python3 -I tests/runner/check_bls_fp_sub_standard_linked_images.py --accelerated > "$out/$name-accelerated-artifacts.json"
python3 -I tests/runner/replay_audited_proofs.py Proofs.BlsFpSubStandardEqual "$out/$name-axioms.log" \
  --isa-module ARM64 Proofs.BlsFpSub.ARMStandardAmbient \
  --isa-module RISCV64 Proofs.BlsFpSub.RISCVStandardEqual \
  --isa-module X86_64 Proofs.BlsFpSubStandardEqual --lean-thread-stack-kb 400000 \
  > "$out/$name-kernel.log" 2>&1
python3 -I tests/runner/hmac_equal.py report --bls-fp-sub-standard
