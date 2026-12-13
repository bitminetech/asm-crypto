#!/bin/sh
set -eu
cd "$(dirname "$0")/../.."
build=${ASM_CRYPTO_BUILD:-build}
output=${ASM_CRYPTO_VERIFICATION_OUTPUT:-"$build/verification"}
mkdir -p "$output"
rm -f "$output/poly1305-blocks-status.json" "$output/checked-equal-poly1305-blocks.json"
ulimit -s 524288
python3 -I tests/runner/check_lean_dependencies.py > "$output/poly1305-blocks-dependencies.json"
python3 -I tests/runner/generate_riscv64_sail_decode.py --check --image poly1305 \
  --output lean --module-prefix Proofs.RISCV64.Generated > "$output/poly1305-blocks-sail-image.log"
lake build +Proofs.Poly1305Blocks:olean +Proofs.SailClaimAudit:olean
lake env lean --tstack=400000 tests/runner/lean/ExpectedPoly1305Blocks.lean > "$output/poly1305-blocks-statement.log"
lake env lean --tstack=400000 tests/runner/lean/CheckPoly1305Blocks.lean > "$output/poly1305-blocks-axioms.log"
python3 -I tests/runner/replay_audited_proofs.py Proofs.Poly1305Blocks "$output/poly1305-blocks-axioms.log" \
  --lean-thread-stack-kb 400000 \
  --isa-module ARM64 Proofs.Poly1305.ARM64BlocksEqual \
  --isa-module RISCV64 Proofs.Poly1305.RISCV64BlocksEqual \
  --isa-module X86_64 Proofs.Poly1305.X86BlocksEqual > "$output/poly1305-blocks-kernel.log" 2>&1
lake env lean --tstack=400000 --run tests/runner/lean/ReplayEqual.lean Proofs.Poly1305.ARM64BlocksEqual \
  Crypto.Poly1305.ARM64.blocks_preservesFPCR > "$output/poly1305-blocks-fpcr-kernel.log" 2>&1
lake env lean --tstack=400000 --run tests/runner/lean/ReplayEqual.lean Proofs.Poly1305.BlocksReference \
  Crypto.Poly1305.blocks_empty Crypto.Poly1305.blocks_native_empty Crypto.Poly1305.blocks_emit_bound Crypto.Poly1305.blocks_pad16_append \
  Crypto.Poly1305.blocks_marked_tail_append Crypto.Poly1305.blocks_full_mac Crypto.Poly1305.blocks_partial_mac \
  Crypto.Poly1305.blocks_aead > "$output/poly1305-blocks-reference-kernel.log" 2>&1
python3 -I tests/runner/check_poly1305_blocks_linked_images.py --build "$build" > "$output/poly1305-blocks-artifacts.json"
python3 -I tests/runner/test_poly1305_blocks_linked_images.py --build "$build" > "$output/poly1305-blocks-mutations.log"
tests/runner/check_poly1305_blocks_native.sh
python3 -I tests/runner/hmac_equal.py report --poly1305-blocks --build "$build" --evidence "$output"
