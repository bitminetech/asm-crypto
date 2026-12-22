#!/bin/sh
# Run with the pinned Lean toolchain and all seven target builds.
set -eu
ulimit -s 524288
cd "$(dirname "$0")/../.."
output=build/verification
mkdir -p "$output"
rm -f "$output/bls-g1-add-select-status.json" "$output/checked-equal-bls-g1-add-select.json"
python3 -I tests/runner/check_lean_dependencies.py > "$output/bls-g1-add-select-dependencies.json"
lake build +Proofs.BlsG1AddSelectEqual:olean +Proofs.SailClaimAudit:olean
lake env lean tests/runner/lean/ExpectedBlsG1AddSelect.lean > "$output/bls-g1-add-select-statement.log"
lake env lean tests/runner/lean/BlsG1AddSelectVectors.lean > "$output/bls-g1-add-select-vectors.log"
lake env lean tests/runner/lean/CheckBlsG1AddSelect.lean > "$output/bls-g1-add-select-axioms.log"
python3 -I tests/runner/check_bls_g1_add_select_images.py > "$output/bls-g1-add-select-artifacts.json"
python3 -I tests/runner/replay_audited_proofs.py --lean-thread-stack-kb 400000 Proofs.BlsG1AddSelectEqual "$output/bls-g1-add-select-axioms.log" --isa-module ARM64 Proofs.BlsG1AddSelect.ARMEqual --isa-module RISCV64 Proofs.BlsG1AddSelect.RISCVEqual --isa-module X86_64 Proofs.BlsG1AddSelect.X86Equal > "$output/bls-g1-add-select-kernel.log" 2>&1
python3 -I tests/runner/hmac_equal.py report --bls-g1-add-select
