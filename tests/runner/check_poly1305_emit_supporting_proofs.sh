#!/bin/sh
set -eu
cd "$(dirname "$0")/../.."
build=${ASM_CRYPTO_BUILD:-build}
output=${ASM_CRYPTO_VERIFICATION_OUTPUT:-"$build/verification"}
mkdir -p "$output"
rm -f "$output/poly1305-emit-status.json" "$output/checked-equal-poly1305-emit.json"
ulimit -s 524288
python3 -I tests/runner/check_lean_dependencies.py > "$output/poly1305-emit-dependencies.json"
python3 -I tests/runner/generate_riscv64_sail_decode.py --check --image poly1305 \
  --output lean --module-prefix Proofs.RISCV64.Generated > "$output/poly1305-emit-sail-image.log"
lake build +Proofs.Poly1305Emit:olean +Proofs.SailClaimAudit:olean
lake env lean --tstack=400000 tests/runner/lean/ExpectedPoly1305Emit.lean > "$output/poly1305-emit-statement.log"
lake env lean --tstack=400000 tests/runner/lean/CheckPoly1305Emit.lean > "$output/poly1305-emit-axioms.log"
python3 -I tests/runner/replay_audited_proofs.py Proofs.Poly1305Emit "$output/poly1305-emit-axioms.log" \
  --lean-thread-stack-kb 400000 \
  --isa-module ARM64 Proofs.Poly1305.ARM64EmitEqual \
  --isa-module RISCV64 Proofs.Poly1305.RISCV64EmitEqual \
  --isa-module X86_64 Proofs.Poly1305.X86EmitEqual > "$output/poly1305-emit-kernel.log" 2>&1
lake env lean --tstack=400000 --run tests/runner/lean/ReplayEqual.lean Proofs.Poly1305.ARM64EmitEqual \
  Crypto.Poly1305.ARM64.emit_preservesFPCR > "$output/poly1305-emit-fpcr-kernel.log" 2>&1
python3 -I tests/runner/check_poly1305_emit_linked_images.py --build "$build" > "$output/poly1305-emit-artifacts.json"
python3 -I tests/runner/test_poly1305_emit_linked_images.py --build "$build" > "$output/poly1305-emit-mutations.log"
tests/runner/check_poly1305_emit_native.sh
python3 -I tests/runner/hmac_equal.py report --poly1305-emit --build "$build" --evidence "$output"
