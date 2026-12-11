#!/bin/sh
# Run with the pinned Lean toolchain and all seven target builds.
set -eu
cd "$(dirname "$0")/../.."
output=build/verification
mkdir -p "$output"
rm -f "$output/x25519-add-status.json" "$output/checked-equal-x25519-add.json" \
    "$output/ed25519-fe-add-status.json" "$output/checked-equal-ed25519-fe-add.json" \
    "$output/ed25519-fe-freeze-status.json" "$output/checked-equal-ed25519-fe-freeze.json"
python3 -I tests/runner/check_lean_dependencies.py > "$output/x25519-add-dependencies.json"
python3 -I tests/runner/test_x25519_add_registration.py
python3 -I tests/runner/test_ed25519_fe_add_registration.py
python3 -I tests/runner/test_ed25519_fe_add_gate.py
python3 -I tests/runner/test_ed25519_fe_freeze_registration.py
lake build +Proofs.X25519AddStandardEqual:olean +Proofs.Ed25519FreezeEqual:olean +Proofs.Ed25519FeAddEqual:olean +Proofs.SailClaimAudit:olean
lake env lean tests/runner/lean/X25519AddVectors.lean > "$output/x25519-add-vectors.log"
lake env lean tests/runner/lean/CheckX25519Add.lean > "$output/x25519-add-axioms.log"
lake env lean tests/runner/lean/CheckEd25519FeAdd.lean > "$output/ed25519-fe-add-axioms.log"
lake env lean tests/runner/lean/Ed25519FeFreezeVectors.lean > "$output/ed25519-fe-freeze-vectors.log"
lake env lean tests/runner/lean/CheckEd25519FeFreeze.lean > "$output/ed25519-fe-freeze-axioms.log"
python3 -I tests/runner/replay_audited_proofs.py Proofs.X25519AddStandardEqual "$output/x25519-add-axioms.log" --isa-module ARM64 Proofs.X25519AddStandard.ARM64Equal --isa-module X86_64 Proofs.X25519AddStandard.X86Equal --isa-module RISCV64 Proofs.X25519AddStandard.RISCV64Equal > "$output/x25519-add-kernel.log" 2>&1
python3 -I tests/runner/replay_audited_proofs.py Proofs.Ed25519FeAddEqual "$output/ed25519-fe-add-axioms.log" --isa-module ARM64 Proofs.Ed25519Add.ARM64Ambient --isa-module X86_64 Proofs.Ed25519Add.X86Ambient --isa-module RISCV64 Proofs.Ed25519Add.RISCV64Ambient > "$output/ed25519-fe-add-kernel.log" 2>&1
lake env lean tests/runner/lean/CheckEd25519AddRFC.lean > "$output/ed25519-fe-add-rfc-axioms.log"
lake env lean --run tests/runner/lean/ReplayEqual.lean Reference.Ed25519AddRFC Crypto.Ed25519.Add.reference_value Crypto.Ed25519.Add.reference_rfc > "$output/ed25519-fe-add-rfc-kernel.log" 2>&1
python3 -I tests/runner/replay_audited_proofs.py Proofs.Ed25519FreezeEqual "$output/ed25519-fe-freeze-axioms.log" --isa-module ARM64 Proofs.Ed25519Freeze.ARM64Ambient --isa-module X86_64 Proofs.Ed25519Freeze.X86Ambient --isa-module RISCV64 Proofs.Ed25519Freeze.RISCV64Ambient > "$output/ed25519-fe-freeze-kernel.log" 2>&1
lake env lean tests/runner/lean/CheckEd25519FreezeRFC.lean > "$output/ed25519-fe-freeze-rfc-axioms.log"
lake env lean --run tests/runner/lean/ReplayEqual.lean Reference.Ed25519FreezeRFC Crypto.Ed25519.Freeze.modulus_eq_rfc Crypto.Ed25519.Freeze.rfcFreeze_value Crypto.Ed25519.Freeze.rfcFreeze_canonical > "$output/ed25519-fe-freeze-rfc-kernel.log" 2>&1
python3 -I tests/runner/hmac_equal.py report --x25519-add
python3 -I tests/runner/hmac_equal.py report --ed25519-fe-add
python3 -I tests/runner/hmac_equal.py report --ed25519-fe-freeze
