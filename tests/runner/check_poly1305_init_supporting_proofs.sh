#!/bin/sh
set -eu
cd "$(dirname "$0")/../.."
output=build/verification
mkdir -p "$output"
rm -f "$output/poly1305-init-status.json" "$output/checked-equal-poly1305-init.json"
ulimit -s 524288
python3 -I tests/runner/check_lean_dependencies.py > "$output/poly1305-init-dependencies.json"
python3 -I tests/runner/generate_riscv64_sail_decode.py --check --image poly1305 \
  --output lean --module-prefix Proofs.RISCV64.Generated > "$output/poly1305-init-sail-image.log"
lake build +Proofs.Poly1305Init:olean +Proofs.SailClaimAudit:olean
lake env lean --tstack=400000 --trust=0 tests/runner/lean/ExpectedPoly1305Init.lean > "$output/poly1305-init-statement.log"
lake env lean --tstack=400000 tests/runner/lean/CheckPoly1305Init.lean > "$output/poly1305-init-axioms.log"
python3 -I tests/runner/replay_audited_proofs.py Proofs.Poly1305Init "$output/poly1305-init-axioms.log" \
  --lean-thread-stack-kb 400000 \
  --isa-module ARM64 Proofs.Poly1305.ARM64InitEqual \
  --isa-module RISCV64 Proofs.Poly1305.RISCV64InitEqual \
  --isa-module X86_64 Proofs.Poly1305.X86InitEqual > "$output/poly1305-init-kernel.log" 2>&1
lake env lean --tstack=400000 --run tests/runner/lean/ReplayEqual.lean Proofs.Poly1305.ARM64InitEqual \
  Crypto.Poly1305.ARM64.FramedInitSchedule.preservesFPCR > "$output/poly1305-init-fpcr-kernel.log" 2>&1
python3 -I tests/runner/check_poly1305_init_linked_images.py > "$output/poly1305-init-artifacts.json"
python3 -I tests/runner/test_poly1305_init_linked_images.py > "$output/poly1305-init-mutations.log"
tests/runner/check_poly1305_init_native.sh
python3 -I tests/runner/hmac_equal.py report --poly1305-init
