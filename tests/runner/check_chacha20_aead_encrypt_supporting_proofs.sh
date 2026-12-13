#!/bin/sh
set -eu
cd "$(dirname "$0")/../.."
build=${ASM_CRYPTO_BUILD:-build}
output=${ASM_CRYPTO_VERIFICATION_OUTPUT:-"$build/verification"}
mkdir -p "$output"
rm -f "$output/chacha20-aead-encrypt-status.json" "$output/checked-equal-chacha20-aead-encrypt.json"
ulimit -s 524288
python3 -I tests/runner/check_lean_dependencies.py > "$output/chacha20-aead-encrypt-dependencies.json"
python3 -I tests/runner/generate_riscv64_sail_decode.py --check --image poly1305 \
  --output lean --module-prefix Proofs.RISCV64.Generated > "$output/chacha20-aead-encrypt-sail-image.log"
lake build +Proofs.ChaCha20AeadEncrypt:olean +Proofs.SailClaimAudit:olean
lake env lean --tstack=400000 tests/runner/lean/ExpectedChaCha20AeadEncrypt.lean > "$output/chacha20-aead-encrypt-statement.log"
lake env lean --tstack=400000 tests/runner/lean/CheckChaCha20AeadEncrypt.lean > "$output/chacha20-aead-encrypt-axioms.log"
python3 -I tests/runner/replay_audited_proofs.py Proofs.ChaCha20AeadEncrypt "$output/chacha20-aead-encrypt-axioms.log" \
  --lean-thread-stack-kb 400000 \
  --isa-module ARM64 Proofs.Poly1305.ARM64EncryptStandard \
  --isa-module RISCV64 Proofs.Poly1305.RISCV64EncryptStandard \
  --isa-module X86_64 Proofs.Poly1305.X86EncryptStandard > "$output/chacha20-aead-encrypt-kernel.log" 2>&1
lake env lean --trust=0 --tstack=400000 --run tests/runner/lean/ReplayEqual.lean Proofs.Poly1305.ARM64EncryptStandard \
  Crypto.Poly1305.ARM64.FramedAeadSchedule.preservesFPCR > "$output/chacha20-aead-encrypt-fpcr-kernel.log" 2>&1
python3 -I tests/runner/check_chacha20_aead_encrypt_linked_images.py --build "$build" > "$output/chacha20-aead-encrypt-artifacts.json"
python3 -I tests/runner/test_chacha20_aead_encrypt_linked_images.py --build "$build" > "$output/chacha20-aead-encrypt-mutations.log"
python3 -I tests/runner/generate_riscv64_sail_decode.py --check --image chacha20 \
  --output lean --module-prefix Proofs.RISCV64.Generated > "$output/chacha20-aead-encrypt-sail-chacha-image.log"
for neighbor in chacha20_block chacha20_xor poly1305_init poly1305_blocks poly1305_emit poly1305_mac; do
  python3 -I "tests/runner/check_${neighbor}_linked_images.py" --build "$build" > "$output/chacha20-aead-encrypt-${neighbor}-artifacts.json"
done
tests/runner/check_chacha20_aead_encrypt_native.sh
python3 -I tests/runner/hmac_equal.py report --aead-encrypt --build "$build" --evidence "$output"
