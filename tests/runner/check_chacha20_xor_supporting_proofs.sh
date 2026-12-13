#!/bin/sh
set -eu
cd "$(dirname "$0")/../.."
build=${ASM_CRYPTO_BUILD:-build}
output=${ASM_CRYPTO_VERIFICATION_OUTPUT:-"$build/verification"}
mkdir -p "$output"
rm -f "$output/chacha20-xor-status.json" "$output/checked-equal-chacha20-xor.json"
ulimit -s 524288
python3 -I tests/runner/check_lean_dependencies.py > "$output/chacha20-xor-dependencies.json"
python3 -I tests/runner/generate_riscv64_sail_decode.py --check --image chacha20 \
  --output lean --module-prefix Proofs.RISCV64.Generated > "$output/chacha20-xor-sail-image.log"
lake build +Proofs.ChaCha20Xor:olean +Proofs.SailClaimAudit:olean
lake env lean --tstack=400000 tests/runner/lean/ExpectedChaCha20Xor.lean > "$output/chacha20-xor-statement.log"
lake env lean --tstack=400000 tests/runner/lean/CheckChaCha20Xor.lean > "$output/chacha20-xor-axioms.log"
python3 -I tests/runner/replay_audited_proofs.py Proofs.ChaCha20Xor "$output/chacha20-xor-axioms.log" \
  --lean-thread-stack-kb 400000 \
  --isa-module ARM64 Proofs.ChaCha20.ARM64XorStandard \
  --isa-module RISCV64 Proofs.ChaCha20.RISCV64XorStandard \
  --isa-module X86_64 Proofs.ChaCha20.X86XorStandard > "$output/chacha20-xor-kernel.log" 2>&1
lake env lean --tstack=400000 --run tests/runner/lean/ReplayEqual.lean Proofs.ChaCha20.ARM64XorStandard \
  Crypto.ChaCha20.ARM64.FramedBlockSchedule.preservesFPCR > "$output/chacha20-xor-fpcr-kernel.log" 2>&1
python3 -I tests/runner/check_chacha20_xor_linked_images.py --build "$build" > "$output/chacha20-xor-artifacts.json"
python3 -I tests/runner/test_chacha20_xor_linked_images.py --build "$build" > "$output/chacha20-xor-mutations.log"
python3 -I tests/runner/check_chacha20_linked_images.py --build "$build" > "$output/chacha20-xor-neighbor-artifacts.json"
tests/runner/check_chacha20_xor_native.sh
python3 -I tests/runner/hmac_equal.py report --chacha-xor --build "$build" --evidence "$output"
