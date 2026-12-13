#!/bin/sh
set -eu
cd "$(dirname "$0")/../.."
build=${ASM_CRYPTO_BUILD:-build}
output=${ASM_CRYPTO_VERIFICATION_OUTPUT:-"$build/verification"}
mkdir -p "$output"
rm -f "$output/chacha20-aead-decrypt-status.json" "$output/checked-equal-chacha20-aead-decrypt.json"
ulimit -s 524288
python3 -I tests/runner/check_lean_dependencies.py > "$output/chacha20-aead-decrypt-dependencies.json"
python3 -I tests/runner/generate_riscv64_sail_decode.py --check --image poly1305 \
  --output lean --module-prefix Proofs.RISCV64.Generated > "$output/chacha20-aead-decrypt-sail-image.log"
lake build +Proofs.ChaCha20AeadDecrypt:olean +Proofs.SailClaimAudit:olean
lake env lean --trust=0 --tstack=400000 tests/runner/lean/ExpectedChaCha20AeadDecrypt.lean > "$output/chacha20-aead-decrypt-statement.log"
lake env lean --trust=0 --tstack=400000 tests/runner/lean/CheckChaCha20AeadDecrypt.lean > "$output/chacha20-aead-decrypt-axioms.log"
python3 -I tests/runner/replay_audited_proofs.py Proofs.ChaCha20AeadDecrypt "$output/chacha20-aead-decrypt-axioms.log" \
  --lean-thread-stack-kb 400000 \
  --isa-module ARM64 Proofs.Poly1305.ARM64DecryptStandard \
  --isa-module RISCV64 Proofs.Poly1305.RISCV64DecryptStandard \
  --isa-module X86_64 Proofs.Poly1305.X86DecryptStandard > "$output/chacha20-aead-decrypt-kernel.log" 2>&1
lake env lean --trust=0 --tstack=400000 --run tests/runner/lean/ReplayEqual.lean Proofs.Poly1305.ARM64DecryptStandard \
  Crypto.Poly1305.ARM64.FramedAeadSchedule.preservesFPCR > "$output/chacha20-aead-decrypt-fpcr-kernel.log" 2>&1
{
  for isa in ARM64 X86 RISCV64; do
    namespace=$isa
    if [ "$isa" = X86 ]; then namespace=X86_64; fi
    lake env lean --trust=0 --tstack=400000 --run tests/runner/lean/ReplayEqual.lean \
      "Proofs.Poly1305.${isa}DecryptStandard" "Crypto.Poly1305.$namespace.AeadTrace.openPrefix"
  done
} > "$output/chacha20-aead-decrypt-prefix-kernel.log" 2>&1
python3 -I tests/runner/check_chacha20_aead_decrypt_linked_images.py --build "$build" > "$output/chacha20-aead-decrypt-artifacts.json"
python3 -I tests/runner/test_chacha20_aead_decrypt_linked_images.py --build "$build" > "$output/chacha20-aead-decrypt-mutations.log"
python3 -I tests/runner/generate_riscv64_sail_decode.py --check --image chacha20 \
  --output lean --module-prefix Proofs.RISCV64.Generated > "$output/chacha20-aead-decrypt-sail-chacha-image.log"
for neighbor in chacha20_aead_encrypt chacha20_block chacha20_xor poly1305_init poly1305_blocks poly1305_emit poly1305_mac; do
  python3 -I "tests/runner/check_${neighbor}_linked_images.py" --build "$build" > "$output/chacha20-aead-decrypt-${neighbor}-artifacts.json"
done
tests/runner/check_chacha20_aead_decrypt_native.sh
python3 -I tests/runner/hmac_equal.py report --aead-decrypt --build "$build" --evidence "$output"
