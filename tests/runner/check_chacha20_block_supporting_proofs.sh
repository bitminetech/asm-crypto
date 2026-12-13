#!/bin/sh
set -eu
cd "$(dirname "$0")/../.."
build=${ASM_CRYPTO_BUILD:-build}
output=${ASM_CRYPTO_VERIFICATION_OUTPUT:-"$build/verification"}
mkdir -p "$output"
rm -f "$output/chacha20-block-status.json" "$output/checked-equal-chacha20-block.json"
ulimit -s 524288
python3 -I tests/runner/check_lean_dependencies.py > "$output/chacha20-block-dependencies.json"
python3 -I tests/runner/generate_riscv64_sail_decode.py --check --image chacha20 \
  --output lean --module-prefix Proofs.RISCV64.Generated > "$output/chacha20-block-sail-image.log"
lake build +Proofs.ChaCha20Block:olean +Proofs.SailClaimAudit:olean
lake env lean --tstack=400000 tests/runner/lean/ExpectedChaCha20Block.lean > "$output/chacha20-block-statement.log"
lake env lean --tstack=400000 tests/runner/lean/CheckChaCha20Block.lean > "$output/chacha20-block-axioms.log"
python3 -I tests/runner/replay_audited_proofs.py Proofs.ChaCha20Block "$output/chacha20-block-axioms.log" \
  --lean-thread-stack-kb 400000 \
  --isa-module ARM64 Proofs.ChaCha20.ARM64BlockEqual \
  --isa-module RISCV64 Proofs.ChaCha20.RISCV64BlockEqual \
  --isa-module X86_64 Proofs.ChaCha20.X86BlockEqual > "$output/chacha20-block-kernel.log" 2>&1
lake env lean --tstack=400000 --run tests/runner/lean/ReplayEqual.lean Proofs.ChaCha20.ARM64BlockEqual \
  Crypto.ChaCha20.ARM64.FramedBlockSchedule.preservesFPCR > "$output/chacha20-block-fpcr-kernel.log" 2>&1
python3 -I tests/runner/check_chacha20_block_linked_images.py --build "$build" > "$output/chacha20-block-artifacts.json"
python3 -I tests/runner/test_chacha20_block_linked_images.py --build "$build" > "$output/chacha20-block-mutations.log"
tests/runner/check_chacha20_block_native.sh
python3 -I tests/runner/hmac_equal.py report --chacha-block --build "$build" --evidence "$output"
