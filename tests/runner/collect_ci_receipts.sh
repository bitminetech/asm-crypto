#!/usr/bin/env bash
set -euo pipefail
eval "$(python3 -c 'import json,os; [print(f"{k.upper().replace(chr(45),chr(95))}_RESULT={v.get(chr(114)+chr(101)+chr(115)+chr(117)+chr(108)+chr(116),chr(34)+chr(34))}") for k,v in json.loads(os.environ.get("NEEDS_JSON","{}")).items()]')"
args=(results build)
ensure_link_tools() {
  export PATH="/usr/lib/llvm-18/bin:$PATH"
  if ! command -v llvm-nm || ! command -v llvm-objdump || ! command -v ld64.lld || ! command -v ld.lld || ! command -v lld-link; then
    bash tests/runner/install_ci_cross_tools.sh
  fi
}
if [ "$SUPPORTING_PROOFS_RESULT" = success ]; then
  if [ -f proof-downloads/supporting-proof-checks/checked-equal.json ]; then
    args+=(proof-downloads/supporting-proof-checks/checked-equal.json)
  fi
  if [ -f proof-downloads/supporting-proof-checks/checked-equal-x86_64.json ]; then
    args+=(--x86-equal-receipt proof-downloads/supporting-proof-checks/checked-equal-x86_64.json)
  fi
  if [ -f proof-downloads/supporting-proof-checks/checked-equal-riscv64.json ]; then
    export PATH="/usr/lib/llvm-18/bin:$PATH"
    if ! command -v llvm-nm || ! command -v ld.lld; then
      bash tests/runner/install_ci_cross_tools.sh
    fi
    args+=(--riscv64-equal-receipt proof-downloads/supporting-proof-checks/checked-equal-riscv64.json)
  fi
fi
if [ "$SUPPORTING_PROOFS_RESULT" = success ] && [ "$HMAC_PROOFS_RESULT" = success ] &&
   [ -f proof-downloads/hmac-proof-checks/checked-equal-hmac-sha256.json ]; then
  export PATH="/usr/lib/llvm-18/bin:$PATH"
  if ! command -v llvm-nm; then
    bash tests/runner/install_ci_cross_tools.sh
  fi
  args+=(--hmac-equal-receipt proof-downloads/hmac-proof-checks/checked-equal-hmac-sha256.json)
fi
if [ "$SUPPORTING_PROOFS_RESULT" = success ] && [ "$HMAC_PROOFS_RESULT" = success ] &&
   [ "$HKDF_PROOFS_RESULT" = success ] &&
   [ -f proof-downloads/supporting-proof-checks/checked-equal.json ] &&
   [ -f proof-downloads/supporting-proof-checks/checked-equal-x86_64.json ] &&
   [ -f proof-downloads/supporting-proof-checks/checked-equal-riscv64.json ] &&
   [ -f proof-downloads/hmac-proof-checks/checked-equal-hmac-sha256.json ] &&
   [ -f proof-downloads/hkdf-proof-checks/checked-equal-hkdf-sha256.json ]; then
  args+=(--hkdf-equal-receipt proof-downloads/hkdf-proof-checks/checked-equal-hkdf-sha256.json)
fi
if [ "$KECCAK_PROOFS_RESULT" = success ] && [ -f proof-downloads/keccak-proof-checks/checked-equal-keccak-256.json ]; then
  export PATH="/usr/lib/llvm-18/bin:$PATH"
  if ! command -v llvm-nm; then
    bash tests/runner/install_ci_cross_tools.sh
  fi
  args+=(--keccak-equal-receipt proof-downloads/keccak-proof-checks/checked-equal-keccak-256.json)
fi
if [ "$CHACHA_BLOCK_PROOFS_RESULT" = success ] && [ -f proof-downloads/chacha20-block-proof-checks/checked-equal-chacha20-block.json ]; then
  ensure_link_tools
  args+=(--chacha-block-equal-receipt proof-downloads/chacha20-block-proof-checks/checked-equal-chacha20-block.json)
fi
if [ "$CHACHA_PROOFS_RESULT" = success ] && [ -f proof-downloads/chacha-proof-checks/checked-equal-chacha20-xor.json ]; then
  export PATH="/usr/lib/llvm-18/bin:$PATH"
  if ! command -v llvm-nm; then
    bash tests/runner/install_ci_cross_tools.sh
  fi
  args+=(--chacha-equal-receipt proof-downloads/chacha-proof-checks/checked-equal-chacha20-xor.json)
fi
if [ "$POLY1305_PROOFS_RESULT" = success ] && [ -f proof-downloads/poly1305-proof-checks/checked-equal-poly1305.json ]; then
  export PATH="/usr/lib/llvm-18/bin:$PATH"
  if ! command -v llvm-nm || ! command -v ld.lld; then
    bash tests/runner/install_ci_cross_tools.sh
  fi
  args+=(--poly1305-equal-receipt proof-downloads/poly1305-proof-checks/checked-equal-poly1305.json)
fi
if [ "$POLY1305_INIT_PROOFS_RESULT" = success ] && [ -f proof-downloads/poly1305-init-proof-checks/checked-equal-poly1305-init.json ]; then
  ensure_link_tools
  args+=(--poly1305-init-equal-receipt proof-downloads/poly1305-init-proof-checks/checked-equal-poly1305-init.json)
fi
if [ "$POLY1305_EMIT_PROOFS_RESULT" = success ] && [ -f proof-downloads/poly1305-emit-proof-checks/checked-equal-poly1305-emit.json ]; then
  ensure_link_tools
  args+=(--poly1305-emit-equal-receipt proof-downloads/poly1305-emit-proof-checks/checked-equal-poly1305-emit.json)
fi
if [ "$POLY1305_BLOCKS_PROOFS_RESULT" = success ] && [ -f proof-downloads/poly1305-blocks-proof-checks/checked-equal-poly1305-blocks.json ]; then
  ensure_link_tools
  args+=(--poly1305-blocks-equal-receipt proof-downloads/poly1305-blocks-proof-checks/checked-equal-poly1305-blocks.json)
fi
if [ "$AEAD_ENCRYPT_PROOFS_RESULT" = success ] &&
   [ -f proof-downloads/aead-encrypt-proof-checks/checked-equal-chacha20-aead-encrypt.json ]; then
  args+=(--aead-encrypt-equal-receipt proof-downloads/aead-encrypt-proof-checks/checked-equal-chacha20-aead-encrypt.json)
fi
if [ "$AEAD_DECRYPT_PROOFS_RESULT" = success ] &&
   [ -f proof-downloads/aead-decrypt-proof-checks/checked-equal-chacha20-aead-decrypt.json ]; then
  args+=(--aead-decrypt-equal-receipt proof-downloads/aead-decrypt-proof-checks/checked-equal-chacha20-aead-decrypt.json)
fi
if [ "$CTR_PROOFS_RESULT" = success ] &&
   { [ -f proof-downloads/ctr-proof-checks/checked-equal-aes128-ctr.json ] || [ -f proof-downloads/ctr-proof-checks/checked-equal-aes128-core.json ]; }; then
  export PATH="/usr/lib/llvm-18/bin:$PATH"
  if ! command -v llvm-nm || ! command -v llvm-objdump || ! command -v ld.lld; then
    bash tests/runner/install_ci_cross_tools.sh
  fi
  if [ -f proof-downloads/ctr-proof-checks/checked-equal-aes128-ctr.json ]; then
    args+=(--ctr-equal-receipt proof-downloads/ctr-proof-checks/checked-equal-aes128-ctr.json)
  fi
  if [ -f proof-downloads/ctr-proof-checks/checked-equal-aes128-core.json ]; then
    args+=(--aes-core-equal-receipt proof-downloads/ctr-proof-checks/checked-equal-aes128-core.json)
  fi
fi
if [ "$AES128_GHASH_PROOFS_RESULT" = success ] && [ -f proof-downloads/aes128-ghash-proof-checks/checked-equal-aes128-ghash.json ]; then
  ensure_link_tools
  args+=(--aes-ghash-equal-receipt proof-downloads/aes128-ghash-proof-checks/checked-equal-aes128-ghash.json)
fi
if [ "$AES128_GCM_AE_PROOFS_RESULT" = success ] && [ -f proof-downloads/aes128-gcm-ae-proof-checks/checked-equal-aes128-gcm-ae.json ]; then
  ensure_link_tools
  args+=(--aes-gcm-ae-equal-receipt proof-downloads/aes128-gcm-ae-proof-checks/checked-equal-aes128-gcm-ae.json)
fi
if [ "$AES128_GCM_AD_PROOFS_RESULT" = success ] && [ -f proof-downloads/aes128-gcm-ad-proof-checks/checked-equal-aes128-gcm-ad.json ]; then
  ensure_link_tools
  args+=(--aes-gcm-ad-equal-receipt proof-downloads/aes128-gcm-ad-proof-checks/checked-equal-aes128-gcm-ad.json)
fi
if [ "$SHA512_INIT_PROOFS_RESULT" = success ] && [ -f proof-downloads/sha512-init-proof-checks/checked-equal-sha512-init.json ]; then
  export PATH="/usr/lib/llvm-18/bin:$PATH"
  if ! command -v llvm-nm || ! command -v llvm-objdump || ! command -v ld.lld; then
    bash tests/runner/install_ci_cross_tools.sh
  fi
  args+=(--sha512-init-equal-receipt proof-downloads/sha512-init-proof-checks/checked-equal-sha512-init.json)
fi
if [ "$X25519_CSWAP_PROOFS_RESULT" = success ] && [ -f proof-downloads/x25519-cswap-proof-checks/checked-equal-x25519-cswap.json ]; then
  export PATH="/usr/lib/llvm-18/bin:$PATH"
  if ! command -v llvm-nm || ! command -v llvm-objdump || ! command -v ld64.lld; then
    bash tests/runner/install_ci_cross_tools.sh
  fi
  args+=(--x25519-cswap-equal-receipt proof-downloads/x25519-cswap-proof-checks/checked-equal-x25519-cswap.json)
fi
if [ "$KZG_CELL_INDICES_PROOFS_RESULT" = success ] && [ -f proof-downloads/kzg-cell-indices-proof-checks/checked-equal-kzg-cell-indices.json ]; then
  export PATH="/usr/lib/llvm-18/bin:$PATH"
  if ! command -v llvm-nm || ! command -v llvm-objdump || ! command -v ld64.lld; then
    bash tests/runner/install_ci_cross_tools.sh
  fi
  args+=(--kzg-cell-indices-equal-receipt proof-downloads/kzg-cell-indices-proof-checks/checked-equal-kzg-cell-indices.json)
fi
if [ "$BLS_FP_NEG_PROOFS_RESULT" = success ] && [ -f proof-downloads/bls-fp-neg-proof-checks/checked-equal-bls-fp-neg.json ]; then
  ensure_link_tools
  args+=(--bls-fp-neg-equal-receipt proof-downloads/bls-fp-neg-proof-checks/checked-equal-bls-fp-neg.json)
fi
if [ "$BLS_G1_NEG_PROOFS_RESULT" = success ] && [ -f proof-downloads/bls-g1-neg-proof-checks/checked-equal-bls-g1-neg.json ]; then
  ensure_link_tools
  args+=(--bls-g1-neg-equal-receipt proof-downloads/bls-g1-neg-proof-checks/checked-equal-bls-g1-neg.json)
fi
if [ "$BLS_G1_DOUBLE_PROOFS_RESULT" = success ] && [ -f proof-downloads/bls-g1-double-proof-checks/checked-equal-bls-g1-double.json ]; then
  ensure_link_tools
  args+=(--bls-g1-double-equal-receipt proof-downloads/bls-g1-double-proof-checks/checked-equal-bls-g1-double.json)
fi
if [ "$BLS_G1_MUL_PROOFS_RESULT" = success ] && [ -f proof-downloads/bls-g1-mul-proof-checks/checked-equal-bls-g1-mul.json ]; then
  ensure_link_tools
  args+=(--bls-g1-mul-equal-receipt proof-downloads/bls-g1-mul-proof-checks/checked-equal-bls-g1-mul.json)
fi
if [ "$BLS_G1_IN_SUBGROUP_PROOFS_RESULT" = success ] && [ -f proof-downloads/bls-g1-in-subgroup-proof-checks/checked-equal-bls-g1-in-subgroup.json ]; then
  ensure_link_tools
  args+=(--bls-g1-in-subgroup-equal-receipt proof-downloads/bls-g1-in-subgroup-proof-checks/checked-equal-bls-g1-in-subgroup.json)
fi
if [ "$BLS_G1_DECODE_PROOFS_RESULT" = success ] && [ -f proof-downloads/bls-g1-decode-proof-checks/checked-equal-bls-g1-decode.json ]; then
  ensure_link_tools
  args+=(--bls-g1-decode-equal-receipt proof-downloads/bls-g1-decode-proof-checks/checked-equal-bls-g1-decode.json)
fi
if [ "$KZG_VALIDATE_G1_PROOFS_RESULT" = success ] && [ -f proof-downloads/kzg-validate-g1-proof-checks/checked-equal-kzg-validate-g1.json ]; then
  ensure_link_tools
  args+=(--kzg-validate-g1-equal-receipt proof-downloads/kzg-validate-g1-proof-checks/checked-equal-kzg-validate-g1.json)
fi
if [ "$BLS_KEY_VALIDATE_POINT_PROOFS_RESULT" = success ] && [ -f proof-downloads/bls-key-validate-point-proof-checks/checked-equal-bls-key-validate-point.json ]; then
  ensure_link_tools
  args+=(--bls-key-validate-point-equal-receipt proof-downloads/bls-key-validate-point-proof-checks/checked-equal-bls-key-validate-point.json)
fi
if [ "$BLS_KEY_VALIDATE_PROOFS_RESULT" = success ] && [ -f proof-downloads/bls-key-validate-proof-checks/checked-equal-bls-key-validate.json ]; then
  ensure_link_tools
  args+=(--bls-key-validate-equal-receipt proof-downloads/bls-key-validate-proof-checks/checked-equal-bls-key-validate.json)
fi
if [ "$BLS_G1_UNCOMPRESS_PROOFS_RESULT" = success ] && [ -f proof-downloads/bls-g1-uncompress-proof-checks/checked-equal-bls-g1-uncompress.json ]; then
  ensure_link_tools
  args+=(--bls-g1-uncompress-equal-receipt proof-downloads/bls-g1-uncompress-proof-checks/checked-equal-bls-g1-uncompress.json)
fi
if [ "$BLS_G1_ADD_PROOFS_RESULT" = success ] && [ -f proof-downloads/bls-g1-add-proof-checks/checked-equal-bls-g1-add.json ]; then
  ensure_link_tools
  args+=(--bls-g1-add-equal-receipt proof-downloads/bls-g1-add-proof-checks/checked-equal-bls-g1-add.json)
fi
if [ "$BLS_G1_ADD_SELECT_PROOFS_RESULT" = success ] && [ -f proof-downloads/bls-g1-add-select-proof-checks/checked-equal-bls-g1-add-select.json ]; then
  ensure_link_tools
  args+=(--bls-g1-add-select-equal-receipt proof-downloads/bls-g1-add-select-proof-checks/checked-equal-bls-g1-add-select.json)
fi
if [ "$BLS_G1_ADD_AFFINE_PROOFS_RESULT" = success ] && [ -f proof-downloads/bls-g1-add-affine-proof-checks/checked-equal-bls-g1-add-affine.json ]; then
  ensure_link_tools
  args+=(--bls-g1-add-affine-equal-receipt proof-downloads/bls-g1-add-affine-proof-checks/checked-equal-bls-g1-add-affine.json)
fi
if [ "$BLS_G2_IN_SUBGROUP_PROOFS_RESULT" = success ] && [ -f proof-downloads/bls-g2-in-subgroup-proof-checks/checked-equal-bls-g2-in-subgroup.json ]; then
  ensure_link_tools
  args+=(--modular-equal-receipt bls-g2-in-subgroup proof-downloads/bls-g2-in-subgroup-proof-checks/checked-equal-bls-g2-in-subgroup.json)
fi
if [ "$BLS_G2_UNCOMPRESS_PROOFS_RESULT" = success ] && [ -f proof-downloads/bls-g2-uncompress-proof-checks/checked-equal-bls-g2-uncompress.json ]; then
  ensure_link_tools
  args+=(--modular-equal-receipt bls-g2-uncompress proof-downloads/bls-g2-uncompress-proof-checks/checked-equal-bls-g2-uncompress.json)
fi
if [ "$BLS_G2_DECODE_PROOFS_RESULT" = success ] && [ -f proof-downloads/bls-g2-decode-proof-checks/checked-equal-bls-g2-decode.json ]; then
  ensure_link_tools
  args+=(--modular-equal-receipt bls-g2-decode proof-downloads/bls-g2-decode-proof-checks/checked-equal-bls-g2-decode.json)
fi
if [ "$BLS_CLEAR_COFACTOR_PROOFS_RESULT" = success ] && [ -f proof-downloads/bls-clear-cofactor-proof-checks/checked-equal-bls-clear-cofactor.json ]; then
  ensure_link_tools
  args+=(--modular-equal-receipt bls-clear-cofactor proof-downloads/bls-clear-cofactor-proof-checks/checked-equal-bls-clear-cofactor.json)
fi
if [ "$BLS_G2_MUL_NEG_X_PROOFS_RESULT" = success ] && [ -f proof-downloads/bls-g2-mul-neg-x-proof-checks/checked-equal-bls-g2-mul-neg-x.json ]; then
  ensure_link_tools
  args+=(--modular-equal-receipt bls-g2-mul-neg-x proof-downloads/bls-g2-mul-neg-x-proof-checks/checked-equal-bls-g2-mul-neg-x.json)
fi
if [ "$BLS_G2_MUL_PROOFS_RESULT" = success ] && [ -f proof-downloads/bls-g2-mul-proof-checks/checked-equal-bls-g2-mul.json ]; then
  ensure_link_tools
  args+=(--modular-equal-receipt bls-g2-mul proof-downloads/bls-g2-mul-proof-checks/checked-equal-bls-g2-mul.json)
fi
if [ "$BLS_MILLER_DOUBLE_PROOFS_RESULT" = success ] && [ -f proof-downloads/bls-miller-double-proof-checks/checked-equal-bls-miller-double.json ]; then
  ensure_link_tools
  args+=(--modular-equal-receipt bls-miller-double proof-downloads/bls-miller-double-proof-checks/checked-equal-bls-miller-double.json)
fi
if [ "$BLS_XMD_PROOFS_RESULT" = success ] && [ -f proof-downloads/bls-xmd-proof-checks/checked-equal-bls-xmd.json ]; then
  ensure_link_tools
  args+=(--modular-equal-receipt bls-xmd proof-downloads/bls-xmd-proof-checks/checked-equal-bls-xmd.json)
fi
if [ "$BLS_EXPAND_MESSAGE_XMD_PROOFS_RESULT" = success ] && [ -f proof-downloads/bls-expand-message-xmd-proof-checks/checked-equal-bls-expand-message-xmd.json ]; then
  ensure_link_tools
  args+=(--modular-equal-receipt bls-expand-message-xmd proof-downloads/bls-expand-message-xmd-proof-checks/checked-equal-bls-expand-message-xmd.json)
fi
if [ "$BLS_FAST_VERIFY_PROOFS_RESULT" = success ] && [ -f proof-downloads/bls-fast-verify-proof-checks/checked-equal-bls-fast-verify.json ]; then
  ensure_link_tools
  args+=(--modular-equal-receipt bls-fast-verify proof-downloads/bls-fast-verify-proof-checks/checked-equal-bls-fast-verify.json)
fi
if [ "$KZG_VERIFY_BLOB_KZG_PROOF_PROOFS_RESULT" = success ] && [ -f proof-downloads/kzg-verify-blob-kzg-proof-proof-checks/checked-equal-kzg-verify-blob-kzg-proof.json ]; then
  ensure_link_tools
  args+=(--modular-equal-receipt kzg-verify-blob-kzg-proof proof-downloads/kzg-verify-blob-kzg-proof-proof-checks/checked-equal-kzg-verify-blob-kzg-proof.json)
fi
if [ "$KZG_VERIFY_BLOB_KZG_PROOF_BATCH_PROOFS_RESULT" = success ] && [ -f proof-downloads/kzg-verify-blob-kzg-proof-batch-proof-checks/checked-equal-kzg-verify-blob-kzg-proof-batch.json ]; then
  ensure_link_tools
  args+=(--modular-equal-receipt kzg-verify-blob-kzg-proof-batch proof-downloads/kzg-verify-blob-kzg-proof-batch-proof-checks/checked-equal-kzg-verify-blob-kzg-proof-batch.json)
fi
if [ "$KZG_CELL_WRAPPERS_PROOFS_RESULT" = success ] && [ -f proof-downloads/kzg-cell-wrappers-proof-checks/checked-equal-kzg-verify-cell-kzg-proof-batch.json ]; then
  ensure_link_tools
  args+=(--modular-equal-receipt kzg-verify-cell-kzg-proof-batch proof-downloads/kzg-cell-wrappers-proof-checks/checked-equal-kzg-verify-cell-kzg-proof-batch.json)
fi
if [ "$KZG_CELL_WRAPPERS_PROOFS_RESULT" = success ] && [ -f proof-downloads/kzg-cell-wrappers-proof-checks/checked-equal-kzg-recover-cells-and-kzg-proofs.json ]; then
  ensure_link_tools
  args+=(--modular-equal-receipt kzg-recover-cells-and-kzg-proofs proof-downloads/kzg-cell-wrappers-proof-checks/checked-equal-kzg-recover-cells-and-kzg-proofs.json)
fi
if [ "$KZG_VERIFY_KZG_PROOF_PROOFS_RESULT" = success ] && [ -f proof-downloads/kzg-verify-kzg-proof-proof-checks/checked-equal-kzg-verify-kzg-proof.json ]; then
  ensure_link_tools
  args+=(--modular-equal-receipt kzg-verify-kzg-proof proof-downloads/kzg-verify-kzg-proof-proof-checks/checked-equal-kzg-verify-kzg-proof.json)
fi
if [ "$KZG_VERIFY_IMPL_PROOFS_RESULT" = success ] && [ -f proof-downloads/kzg-verify-impl-proof-checks/checked-equal-kzg-verify-impl.json ]; then
  ensure_link_tools
  args+=(--modular-equal-receipt kzg-verify-impl proof-downloads/kzg-verify-impl-proof-checks/checked-equal-kzg-verify-impl.json)
fi
if [ "$KZG_TRUSTED_SETUP_OF_BYTES_PROOFS_RESULT" = success ] && [ -f proof-downloads/kzg-trusted-setup-of-bytes-proof-checks/checked-equal-kzg-trusted-setup-of-bytes.json ]; then
  ensure_link_tools
  args+=(--modular-equal-receipt kzg-trusted-setup-of-bytes proof-downloads/kzg-trusted-setup-of-bytes-proof-checks/checked-equal-kzg-trusted-setup-of-bytes.json)
fi
if [ "$BLS_ETH_FAST_AGGREGATE_VERIFY_PROOFS_RESULT" = success ] && [ -f proof-downloads/bls-eth-fast-aggregate-verify-proof-checks/checked-equal-bls-eth-fast-aggregate-verify.json ]; then
  ensure_link_tools
  args+=(--modular-equal-receipt bls-eth-fast-aggregate-verify proof-downloads/bls-eth-fast-aggregate-verify-proof-checks/checked-equal-bls-eth-fast-aggregate-verify.json)
fi
if [ "$BLS_FAST_AGGREGATE_VERIFY_CACHED_PROOFS_RESULT" = success ] && [ -f proof-downloads/bls-fast-aggregate-verify-cached-proof-checks/checked-equal-bls-fast-aggregate-verify-cached.json ]; then
  ensure_link_tools
  args+=(--modular-equal-receipt bls-fast-aggregate-verify-cached proof-downloads/bls-fast-aggregate-verify-cached-proof-checks/checked-equal-bls-fast-aggregate-verify-cached.json)
fi
if [ "$BLS_FAST_AGGREGATE_VERIFY_PROOFS_RESULT" = success ] && [ -f proof-downloads/bls-fast-aggregate-verify-proof-checks/checked-equal-bls-fast-aggregate-verify.json ]; then
  ensure_link_tools
  args+=(--modular-equal-receipt bls-fast-aggregate-verify proof-downloads/bls-fast-aggregate-verify-proof-checks/checked-equal-bls-fast-aggregate-verify.json)
fi
if [ "$BLS_VERIFY_PROOFS_RESULT" = success ] && [ -f proof-downloads/bls-verify-proof-checks/checked-equal-bls-verify.json ]; then
  ensure_link_tools
  args+=(--modular-equal-receipt bls-verify proof-downloads/bls-verify-proof-checks/checked-equal-bls-verify.json)
fi
if [ "$BLS_CORE_VERIFY_PROOFS_RESULT" = success ] && [ -f proof-downloads/bls-core-verify-proof-checks/checked-equal-bls-core-verify.json ]; then
  ensure_link_tools
  args+=(--modular-equal-receipt bls-core-verify proof-downloads/bls-core-verify-proof-checks/checked-equal-bls-core-verify.json)
fi
if [ "$BLS_CORE_VERIFY_POINT_PROOFS_RESULT" = success ] && [ -f proof-downloads/bls-core-verify-point-proof-checks/checked-equal-bls-core-verify-point.json ]; then
  ensure_link_tools
  args+=(--modular-equal-receipt bls-core-verify-point proof-downloads/bls-core-verify-point-proof-checks/checked-equal-bls-core-verify-point.json)
fi
if [ "$BLS_PAIRING_CHECK_PROOFS_RESULT" = success ] && [ -f proof-downloads/bls-pairing-check-proof-checks/checked-equal-bls-pairing-check.json ]; then
  ensure_link_tools
  args+=(--modular-equal-receipt bls-pairing-check proof-downloads/bls-pairing-check-proof-checks/checked-equal-bls-pairing-check.json)
fi
if [ "$BLS_MILLER_LOOP_PROOFS_RESULT" = success ] && [ -f proof-downloads/bls-miller-loop-proof-checks/checked-equal-bls-miller-loop.json ]; then
  ensure_link_tools
  args+=(--modular-equal-receipt bls-miller-loop proof-downloads/bls-miller-loop-proof-checks/checked-equal-bls-miller-loop.json)
fi
if [ "$BLS_SIGN_PROOFS_RESULT" = success ] && [ -f proof-downloads/bls-sign-proof-checks/checked-equal-bls-sign.json ]; then
  ensure_link_tools
  args+=(--modular-equal-receipt bls-sign proof-downloads/bls-sign-proof-checks/checked-equal-bls-sign.json)
fi
if [ "$BLS_HASH_TO_G2_PROOFS_RESULT" = success ] && [ -f proof-downloads/bls-hash-to-g2-proof-checks/checked-equal-bls-hash-to-g2.json ]; then
  ensure_link_tools
  args+=(--modular-equal-receipt bls-hash-to-g2 proof-downloads/bls-hash-to-g2-proof-checks/checked-equal-bls-hash-to-g2.json)
fi
if [ "$BLS_HASH_TO_G2_POINT_PROOFS_RESULT" = success ] && [ -f proof-downloads/bls-hash-to-g2-point-proof-checks/checked-equal-bls-hash-to-g2-point.json ]; then
  ensure_link_tools
  args+=(--modular-equal-receipt bls-hash-to-g2-point proof-downloads/bls-hash-to-g2-point-proof-checks/checked-equal-bls-hash-to-g2-point.json)
fi
if [ "$BLS_SIMPLE_SWU_PROOFS_RESULT" = success ] && [ -f proof-downloads/bls-simple-swu-proof-checks/checked-equal-bls-simple-swu.json ]; then
  ensure_link_tools
  args+=(--modular-equal-receipt bls-simple-swu proof-downloads/bls-simple-swu-proof-checks/checked-equal-bls-simple-swu.json)
fi
if [ "$BLS_AGGREGATE_PROOFS_RESULT" = success ] && [ -f proof-downloads/bls-aggregate-proof-checks/checked-equal-bls-aggregate.json ]; then
  ensure_link_tools
  args+=(--modular-equal-receipt bls-aggregate proof-downloads/bls-aggregate-proof-checks/checked-equal-bls-aggregate.json)
fi
if [ "$BLS_MILLER_ADD_PROOFS_RESULT" = success ] && [ -f proof-downloads/bls-miller-add-proof-checks/checked-equal-bls-miller-add.json ]; then
  ensure_link_tools
  args+=(--modular-equal-receipt bls-miller-add proof-downloads/bls-miller-add-proof-checks/checked-equal-bls-miller-add.json)
fi
if [ "$BLS_G2_ADD_PROOFS_RESULT" = success ] && [ -f proof-downloads/bls-g2-add-proof-checks/checked-equal-bls-g2-add.json ]; then
  ensure_link_tools
  args+=(--bls-g2-add-equal-receipt proof-downloads/bls-g2-add-proof-checks/checked-equal-bls-g2-add.json)
fi
if [ "$BLS_G2_DOUBLE_PROOFS_RESULT" = success ] && [ -f proof-downloads/bls-g2-double-proof-checks/checked-equal-bls-g2-double.json ]; then
  ensure_link_tools
  args+=(--bls-g2-double-equal-receipt proof-downloads/bls-g2-double-proof-checks/checked-equal-bls-g2-double.json)
fi
if [ "$BLS_G2_NEG_PROOFS_RESULT" = success ] && [ -f proof-downloads/bls-g2-neg-proof-checks/checked-equal-bls-g2-neg.json ]; then
  ensure_link_tools
  args+=(--bls-g2-neg-equal-receipt proof-downloads/bls-g2-neg-proof-checks/checked-equal-bls-g2-neg.json)
fi
if [ "$BLS_FP_SUB_PROOFS_RESULT" = success ] && [ -f proof-downloads/bls-fp-sub-proof-checks/checked-equal-bls-fp-sub.json ]; then
  ensure_link_tools
  args+=(--bls-fp-sub-equal-receipt proof-downloads/bls-fp-sub-proof-checks/checked-equal-bls-fp-sub.json)
fi
if [ "$BLS_FP_ADD_PROOFS_RESULT" = success ] && [ -f proof-downloads/bls-fp-add-proof-checks/checked-equal-bls-fp-add.json ]; then
  ensure_link_tools
  args+=(--bls-fp-add-equal-receipt proof-downloads/bls-fp-add-proof-checks/checked-equal-bls-fp-add.json)
fi
if [ "$BLS_FP2_ADD_COMPAT_PROOFS_RESULT" = success ] && [ -f proof-downloads/bls-fp2-add-compat-proof-checks/checked-equal-bls-fp2-add-compat.json ]; then
  ensure_link_tools
  args+=(--bls-fp2-add-compat-equal-receipt proof-downloads/bls-fp2-add-compat-proof-checks/checked-equal-bls-fp2-add-compat.json)
fi
if [ "$BLS_FP2_SUB_COMPAT_PROOFS_RESULT" = success ] && [ -f proof-downloads/bls-fp2-sub-compat-proof-checks/checked-equal-bls-fp2-sub-compat.json ]; then
  ensure_link_tools
  args+=(--bls-fp2-sub-compat-equal-receipt proof-downloads/bls-fp2-sub-compat-proof-checks/checked-equal-bls-fp2-sub-compat.json)
fi
if [ "$BLS_FP2_MUL_NR_COMPAT_PROOFS_RESULT" = success ] && [ -f proof-downloads/bls-fp2-mul-nr-compat-proof-checks/checked-equal-bls-fp2-mul-nr-compat.json ]; then
  ensure_link_tools
  args+=(--bls-fp2-mul-nr-compat-equal-receipt proof-downloads/bls-fp2-mul-nr-compat-proof-checks/checked-equal-bls-fp2-mul-nr-compat.json)
fi
if [ "$BLS_FP2_NEG_LEGACY_PROOFS_RESULT" = success ] && [ -f proof-downloads/bls-fp2-neg-legacy-proof-checks/checked-equal-bls-fp2-neg-legacy.json ]; then
  ensure_link_tools
  args+=(--bls-fp2-neg-legacy-equal-receipt proof-downloads/bls-fp2-neg-legacy-proof-checks/checked-equal-bls-fp2-neg-legacy.json)
fi
if [ "$BLS_FP2_ADD_PROOFS_RESULT" = success ] && [ -f proof-downloads/bls-fp2-add-proof-checks/checked-equal-bls-fp2-add.json ]; then
  ensure_link_tools
  args+=(--bls-fp2-add-equal-receipt proof-downloads/bls-fp2-add-proof-checks/checked-equal-bls-fp2-add.json)
fi
if [ "$BLS_FP2_SUB_PROOFS_RESULT" = success ] && [ -f proof-downloads/bls-fp2-sub-proof-checks/checked-equal-bls-fp2-sub.json ]; then
  ensure_link_tools
  args+=(--bls-fp2-sub-equal-receipt proof-downloads/bls-fp2-sub-proof-checks/checked-equal-bls-fp2-sub.json)
fi
if [ "$BLS_FP2_NEG_PROOFS_RESULT" = success ] && [ -f proof-downloads/bls-fp2-neg-proof-checks/checked-equal-bls-fp2-neg.json ]; then
  ensure_link_tools
  args+=(--bls-fp2-neg-equal-receipt proof-downloads/bls-fp2-neg-proof-checks/checked-equal-bls-fp2-neg.json)
fi
if [ "$BLS_FP6_ADD_PROOFS_RESULT" = success ] && [ -f proof-downloads/bls-fp6-add-proof-checks/checked-equal-bls-fp6-add.json ]; then
  ensure_link_tools
  args+=(--bls-fp6-add-equal-receipt proof-downloads/bls-fp6-add-proof-checks/checked-equal-bls-fp6-add.json)
fi
if [ "$BLS_FP6_SUB_PROOFS_RESULT" = success ] && [ -f proof-downloads/bls-fp6-sub-proof-checks/checked-equal-bls-fp6-sub.json ]; then
  ensure_link_tools
  args+=(--bls-fp6-sub-equal-receipt proof-downloads/bls-fp6-sub-proof-checks/checked-equal-bls-fp6-sub.json)
fi
if [ "$BLS_FP6_NEG_PROOFS_RESULT" = success ] && [ -f proof-downloads/bls-fp6-neg-proof-checks/checked-equal-bls-fp6-neg.json ]; then
  ensure_link_tools
  args+=(--bls-fp6-neg-equal-receipt proof-downloads/bls-fp6-neg-proof-checks/checked-equal-bls-fp6-neg.json)
fi
if [ "$BLS_FP12_CONJUGATE_PROOFS_RESULT" = success ] && [ -f proof-downloads/bls-fp12-conjugate-proof-checks/checked-equal-bls-fp12-conjugate.json ]; then
  ensure_link_tools
  args+=(--bls-fp12-conjugate-equal-receipt proof-downloads/bls-fp12-conjugate-proof-checks/checked-equal-bls-fp12-conjugate.json)
fi
if [ "$BLS_FP2_MUL_NR_PROOFS_RESULT" = success ] && [ -f proof-downloads/bls-fp2-mul-nr-proof-checks/checked-equal-bls-fp2-mul-nr.json ]; then
  ensure_link_tools
  args+=(--bls-fp2-mul-nr-equal-receipt proof-downloads/bls-fp2-mul-nr-proof-checks/checked-equal-bls-fp2-mul-nr.json)
fi
if [ "$P256_MOD_MUL_PROOFS_RESULT" = success ] && [ -f proof-downloads/p256-mod-mul-proof-checks/checked-equal-p256-mod-mul.json ]; then
  ensure_link_tools
  args+=(--p256-mod-mul-equal-receipt proof-downloads/p256-mod-mul-proof-checks/checked-equal-p256-mod-mul.json)
fi
if [ "$P256_MOD_MUL_PROOFS_RESULT" = success ] && [ -f proof-downloads/p256-mod-mul-proof-checks/checked-equal-secp256k1-mod-mul.json ]; then
  ensure_link_tools
  args+=(--secp256k1-mod-mul-equal-receipt proof-downloads/p256-mod-mul-proof-checks/checked-equal-secp256k1-mod-mul.json)
fi
if [ "$P256_MOD_POW_PROOFS_RESULT" = success ] && [ -f proof-downloads/p256-mod-pow-proof-checks/checked-equal-p256-mod-pow.json ]; then
  ensure_link_tools
  args+=(--modular-equal-receipt p256-mod-pow proof-downloads/p256-mod-pow-proof-checks/checked-equal-p256-mod-pow.json)
fi
if [ "$P256_MOD_POW_PROOFS_RESULT" = success ] && [ -f proof-downloads/p256-mod-pow-proof-checks/checked-equal-secp256k1-mod-pow.json ]; then
  ensure_link_tools
  args+=(--modular-equal-receipt secp256k1-mod-pow proof-downloads/p256-mod-pow-proof-checks/checked-equal-secp256k1-mod-pow.json)
fi
if [ "$P256_ECDH_PROOFS_RESULT" = success ] && [ -f proof-downloads/p256-ecdh-proof-checks/checked-equal-p256-ecdh.json ]; then
  ensure_link_tools
  args+=(--modular-equal-receipt p256-ecdh proof-downloads/p256-ecdh-proof-checks/checked-equal-p256-ecdh.json)
fi
if [ "$P256_POINT_LOAD_PROOFS_RESULT" = success ] && [ -f proof-downloads/p256-point-load-proof-checks/checked-equal-p256-point-load.json ]; then
  ensure_link_tools
  args+=(--modular-equal-receipt p256-point-load proof-downloads/p256-point-load-proof-checks/checked-equal-p256-point-load.json)
fi
if [ "$P256_POINT_ADD_PROOFS_RESULT" = success ] && [ -f proof-downloads/p256-point-add-proof-checks/checked-equal-p256-point-add.json ]; then
  ensure_link_tools
  args+=(--modular-equal-receipt p256-point-add proof-downloads/p256-point-add-proof-checks/checked-equal-p256-point-add.json)
fi
if [ "$P256_POINT_DOUBLE_PROOFS_RESULT" = success ] && [ -f proof-downloads/p256-point-double-proof-checks/checked-equal-p256-point-double.json ]; then
  ensure_link_tools
  args+=(--modular-equal-receipt p256-point-double proof-downloads/p256-point-double-proof-checks/checked-equal-p256-point-double.json)
fi
if [ "$SECP256K1_ECDH_PROOFS_RESULT" = success ] && [ -f proof-downloads/secp256k1-ecdh-proof-checks/checked-equal-secp256k1-ecdh.json ]; then
  ensure_link_tools
  args+=(--modular-equal-receipt secp256k1-ecdh proof-downloads/secp256k1-ecdh-proof-checks/checked-equal-secp256k1-ecdh.json)
fi
if [ "$SECP256K1_DECOMPRESS_PROOFS_RESULT" = success ] && [ -f proof-downloads/secp256k1-decompress-proof-checks/checked-equal-secp256k1-decompress.json ]; then
  ensure_link_tools
  args+=(--modular-equal-receipt secp256k1-decompress proof-downloads/secp256k1-decompress-proof-checks/checked-equal-secp256k1-decompress.json)
fi
if [ "$SECP256K1_LIFT_X_PROOFS_RESULT" = success ] && [ -f proof-downloads/secp256k1-lift-x-proof-checks/checked-equal-secp256k1-lift-x.json ]; then
  ensure_link_tools
  args+=(--modular-equal-receipt secp256k1-lift-x proof-downloads/secp256k1-lift-x-proof-checks/checked-equal-secp256k1-lift-x.json)
fi
if [ "$SECP256K1_PUBLIC_KEY_PROOFS_RESULT" = success ] && [ -f proof-downloads/secp256k1-public-key-proof-checks/checked-equal-secp256k1-public-key.json ]; then
  ensure_link_tools
  args+=(--modular-equal-receipt secp256k1-public-key proof-downloads/secp256k1-public-key-proof-checks/checked-equal-secp256k1-public-key.json)
fi
if [ "$SECP256K1_POINT_MUL_PROOFS_RESULT" = success ] && [ -f proof-downloads/secp256k1-point-mul-proof-checks/checked-equal-secp256k1-point-mul.json ]; then
  ensure_link_tools
  args+=(--modular-equal-receipt secp256k1-point-mul proof-downloads/secp256k1-point-mul-proof-checks/checked-equal-secp256k1-point-mul.json)
fi
if [ "$SECP256K1_POINT_ADD_PROOFS_RESULT" = success ] && [ -f proof-downloads/secp256k1-point-add-proof-checks/checked-equal-secp256k1-point-add.json ]; then
  ensure_link_tools
  args+=(--modular-equal-receipt secp256k1-point-add proof-downloads/secp256k1-point-add-proof-checks/checked-equal-secp256k1-point-add.json)
fi
if [ "$SECP256K1_POINT_DOUBLE_PROOFS_RESULT" = success ] && [ -f proof-downloads/secp256k1-point-double-proof-checks/checked-equal-secp256k1-point-double.json ]; then
  ensure_link_tools
  args+=(--modular-equal-receipt secp256k1-point-double proof-downloads/secp256k1-point-double-proof-checks/checked-equal-secp256k1-point-double.json)
fi
if [ "$SECP256K1_POINT_AFFINE_PROOFS_RESULT" = success ] && [ -f proof-downloads/secp256k1-point-affine-proof-checks/checked-equal-secp256k1-point-affine.json ]; then
  ensure_link_tools
  args+=(--modular-equal-receipt secp256k1-point-affine proof-downloads/secp256k1-point-affine-proof-checks/checked-equal-secp256k1-point-affine.json)
fi
if [ "$P256_POINT_AFFINE_PROOFS_RESULT" = success ] && [ -f proof-downloads/p256-point-affine-proof-checks/checked-equal-p256-point-affine.json ]; then
  ensure_link_tools
  args+=(--modular-equal-receipt p256-point-affine proof-downloads/p256-point-affine-proof-checks/checked-equal-p256-point-affine.json)
fi
if [ "$P256_POINT_MUL_PROOFS_RESULT" = success ] && [ -f proof-downloads/p256-point-mul-proof-checks/checked-equal-p256-point-mul.json ]; then
  ensure_link_tools
  args+=(--modular-equal-receipt p256-point-mul proof-downloads/p256-point-mul-proof-checks/checked-equal-p256-point-mul.json)
fi
if [ "$P256_PUBLIC_KEY_PROOFS_RESULT" = success ] && [ -f proof-downloads/p256-public-key-proof-checks/checked-equal-p256-public-key.json ]; then
  ensure_link_tools
  args+=(--modular-equal-receipt p256-public-key proof-downloads/p256-public-key-proof-checks/checked-equal-p256-public-key.json)
fi
if [ "$P256_SIGN_PROOFS_RESULT" = success ] && [ -f proof-downloads/p256-sign-proof-checks/checked-equal-p256-sign.json ]; then
  ensure_link_tools
  args+=(--modular-equal-receipt p256-sign proof-downloads/p256-sign-proof-checks/checked-equal-p256-sign.json)
fi
if [ "$P256_VERIFY_PROOFS_RESULT" = success ] && [ -f proof-downloads/p256-verify-proof-checks/checked-equal-p256-verify.json ]; then
  ensure_link_tools
  args+=(--modular-equal-receipt p256-verify proof-downloads/p256-verify-proof-checks/checked-equal-p256-verify.json)
fi
if [ "$SECP256K1_SIGN_PROOFS_RESULT" = success ] && [ -f proof-downloads/secp256k1-sign-proof-checks/checked-equal-secp256k1-sign.json ]; then
  ensure_link_tools
  args+=(--modular-equal-receipt secp256k1-sign proof-downloads/secp256k1-sign-proof-checks/checked-equal-secp256k1-sign.json)
fi
if [ "$SECP256K1_VERIFY_PROOFS_RESULT" = success ] && [ -f proof-downloads/secp256k1-verify-proof-checks/checked-equal-secp256k1-verify.json ]; then
  ensure_link_tools
  args+=(--modular-equal-receipt secp256k1-verify proof-downloads/secp256k1-verify-proof-checks/checked-equal-secp256k1-verify.json)
fi
if [ "$BLS_FP_MUL_PROOFS_RESULT" = success ] && [ -f proof-downloads/bls-fp-mul-proof-checks/checked-equal-bls-fp-mul.json ]; then
  ensure_link_tools
  args+=(--bls-fp-mul-equal-receipt proof-downloads/bls-fp-mul-proof-checks/checked-equal-bls-fp-mul.json)
fi
if [ "$BLS_FP2_MUL_PROOFS_RESULT" = success ] && [ -f proof-downloads/bls-fp2-mul-proof-checks/checked-equal-bls-fp2-mul.json ]; then
  ensure_link_tools
  args+=(--bls-fp2-mul-equal-receipt proof-downloads/bls-fp2-mul-proof-checks/checked-equal-bls-fp2-mul.json)
fi
if [ "$BLS_FP2_SQUARE_PROOFS_RESULT" = success ] && [ -f proof-downloads/bls-fp2-square-proof-checks/checked-equal-bls-fp2-square.json ]; then
  ensure_link_tools
  args+=(--bls-fp2-square-equal-receipt proof-downloads/bls-fp2-square-proof-checks/checked-equal-bls-fp2-square.json)
fi
if [ "$BLS_FP2_MUL_FP_PROOFS_RESULT" = success ] && [ -f proof-downloads/bls-fp2-mul-fp-proof-checks/checked-equal-bls-fp2-mul-fp.json ]; then
  ensure_link_tools
  args+=(--bls-fp2-mul-fp-equal-receipt proof-downloads/bls-fp2-mul-fp-proof-checks/checked-equal-bls-fp2-mul-fp.json)
fi
if [ "$BLS_FP_ADD_STANDARD_PROOFS_RESULT" = success ] && [ -f proof-downloads/bls-fp-add-standard-proof-checks/checked-equal-bls-fp-add-standard.json ]; then
  ensure_link_tools
  args+=(--bls-fp-add-standard-equal-receipt proof-downloads/bls-fp-add-standard-proof-checks/checked-equal-bls-fp-add-standard.json)
fi
if [ "$BLS_FP_MUL_STANDARD_PROOFS_RESULT" = success ] && [ -f proof-downloads/bls-fp-mul-standard-proof-checks/checked-equal-bls-fp-mul-standard.json ]; then
  ensure_link_tools
  args+=(--bls-fp-mul-standard-equal-receipt proof-downloads/bls-fp-mul-standard-proof-checks/checked-equal-bls-fp-mul-standard.json)
fi
if [ "$BLS_FP_SUB_STANDARD_PROOFS_RESULT" = success ] && [ -f proof-downloads/bls-fp-sub-standard-proof-checks/checked-equal-bls-fp-sub-standard.json ]; then
  ensure_link_tools
  args+=(--bls-fp-sub-standard-equal-receipt proof-downloads/bls-fp-sub-standard-proof-checks/checked-equal-bls-fp-sub-standard.json)
fi
if [ "$BLS_FP_POW_PROOFS_RESULT" = success ] && [ -f proof-downloads/bls-fp-pow-proof-checks/checked-equal-bls-fp-pow.json ]; then
  ensure_link_tools
  args+=(--bls-fp-pow-equal-receipt proof-downloads/bls-fp-pow-proof-checks/checked-equal-bls-fp-pow.json)
fi
if [ "$BLS_FP_INVERSE_PROOFS_RESULT" = success ] && [ -f proof-downloads/bls-fp-inverse-proof-checks/checked-equal-bls-fp-inverse.json ]; then
  ensure_link_tools
  args+=(--bls-fp-inverse-equal-receipt proof-downloads/bls-fp-inverse-proof-checks/checked-equal-bls-fp-inverse.json)
fi
if [ "$BLS_FP2_INVERSE_PROOFS_RESULT" = success ] && [ -f proof-downloads/bls-fp2-inverse-proof-checks/checked-equal-bls-fp2-inverse.json ]; then
  ensure_link_tools
  args+=(--bls-fp2-inverse-equal-receipt proof-downloads/bls-fp2-inverse-proof-checks/checked-equal-bls-fp2-inverse.json)
fi
if [ "$BLS_G1_AFFINE_PROOFS_RESULT" = success ] && [ -f proof-downloads/bls-g1-affine-proof-checks/checked-equal-bls-g1-affine.json ]; then
  ensure_link_tools
  args+=(--bls-g1-affine-equal-receipt proof-downloads/bls-g1-affine-proof-checks/checked-equal-bls-g1-affine.json)
fi
if [ "$BLS_G1_COMPRESS_PROOFS_RESULT" = success ] && [ -f proof-downloads/bls-g1-compress-proof-checks/checked-equal-bls-g1-compress.json ]; then
  ensure_link_tools
  args+=(--bls-g1-compress-equal-receipt proof-downloads/bls-g1-compress-proof-checks/checked-equal-bls-g1-compress.json)
fi
if [ "$BLS_G2_COMPRESS_PROOFS_RESULT" = success ] && [ -f proof-downloads/bls-g2-compress-proof-checks/checked-equal-bls-g2-compress.json ]; then
  ensure_link_tools
  args+=(--bls-g2-compress-equal-receipt proof-downloads/bls-g2-compress-proof-checks/checked-equal-bls-g2-compress.json)
fi
if [ "$BLS_G2_AFFINE_PROOFS_RESULT" = success ] && [ -f proof-downloads/bls-g2-affine-proof-checks/checked-equal-bls-g2-affine.json ]; then
  ensure_link_tools
  args+=(--bls-g2-affine-equal-receipt proof-downloads/bls-g2-affine-proof-checks/checked-equal-bls-g2-affine.json)
fi
if [ "$BLS_PSI2_PROOFS_RESULT" = success ] && [ -f proof-downloads/bls-psi2-proof-checks/checked-equal-bls-psi2.json ]; then
  ensure_link_tools
  args+=(--bls-psi2-equal-receipt proof-downloads/bls-psi2-proof-checks/checked-equal-bls-psi2.json)
fi
if [ "$BLS_PSI_PROOFS_RESULT" = success ] && [ -f proof-downloads/bls-psi-proof-checks/checked-equal-bls-psi.json ]; then
  ensure_link_tools
  args+=(--bls-psi-equal-receipt proof-downloads/bls-psi-proof-checks/checked-equal-bls-psi.json)
fi
if [ "$BLS_FP6_INVERSE_PROOFS_RESULT" = success ] && [ -f proof-downloads/bls-fp6-inverse-proof-checks/checked-equal-bls-fp6-inverse.json ]; then
  ensure_link_tools
  args+=(--bls-fp6-inverse-equal-receipt proof-downloads/bls-fp6-inverse-proof-checks/checked-equal-bls-fp6-inverse.json)
fi
if [ "$BLS_FP12_INVERSE_PROOFS_RESULT" = success ] && [ -f proof-downloads/bls-fp12-inverse-proof-checks/checked-equal-bls-fp12-inverse.json ]; then
  ensure_link_tools
  args+=(--bls-fp12-inverse-equal-receipt proof-downloads/bls-fp12-inverse-proof-checks/checked-equal-bls-fp12-inverse.json)
fi
if [ "$BLS_FP2_SQRT_PROOFS_RESULT" = success ] && [ -f proof-downloads/bls-fp2-sqrt-proof-checks/checked-equal-bls-fp2-sqrt.json ]; then
  ensure_link_tools
  args+=(--bls-fp2-sqrt-equal-receipt proof-downloads/bls-fp2-sqrt-proof-checks/checked-equal-bls-fp2-sqrt.json)
fi
if [ "$BLS_FP_CANONICAL_PROOFS_RESULT" = success ] && [ -f proof-downloads/bls-fp-canonical-proof-checks/checked-equal-bls-fp-canonical.json ]; then
  ensure_link_tools
  args+=(--bls-fp-canonical-equal-receipt proof-downloads/bls-fp-canonical-proof-checks/checked-equal-bls-fp-canonical.json)
fi
if [ "$BLS_FP_FROM_BYTES_PROOFS_RESULT" = success ] && [ -f proof-downloads/bls-fp-from-bytes-proof-checks/checked-equal-bls-fp-from-bytes.json ]; then
  ensure_link_tools
  args+=(--bls-fp-from-bytes-equal-receipt proof-downloads/bls-fp-from-bytes-proof-checks/checked-equal-bls-fp-from-bytes.json)
fi
if [ "$BLS_FP_TO_BYTES_PROOFS_RESULT" = success ] && [ -f proof-downloads/bls-fp-to-bytes-proof-checks/checked-equal-bls-fp-to-bytes.json ]; then
  ensure_link_tools
  args+=(--bls-fp-to-bytes-equal-receipt proof-downloads/bls-fp-to-bytes-proof-checks/checked-equal-bls-fp-to-bytes.json)
fi
if [ "$BLS_FP_SIGN_BIT_PROOFS_RESULT" = success ] && [ -f proof-downloads/bls-fp-sign-bit-proof-checks/checked-equal-bls-fp-sign-bit.json ]; then
  ensure_link_tools
  args+=(--bls-fp-sign-bit-equal-receipt proof-downloads/bls-fp-sign-bit-proof-checks/checked-equal-bls-fp-sign-bit.json)
fi
if [ "$BLS_FP2_SIGN_BIT_PROOFS_RESULT" = success ] && [ -f proof-downloads/bls-fp2-sign-bit-proof-checks/checked-equal-bls-fp2-sign-bit.json ]; then
  ensure_link_tools
  args+=(--bls-fp2-sign-bit-equal-receipt proof-downloads/bls-fp2-sign-bit-proof-checks/checked-equal-bls-fp2-sign-bit.json)
fi
if [ "$BLS_FP2_SGN0_PROOFS_RESULT" = success ] && [ -f proof-downloads/bls-fp2-sgn0-proof-checks/checked-equal-bls-fp2-sgn0.json ]; then
  ensure_link_tools
  args+=(--bls-fp2-sgn0-equal-receipt proof-downloads/bls-fp2-sgn0-proof-checks/checked-equal-bls-fp2-sgn0.json)
fi
if [ "$BLS_FP_FROM_BYTES64_PROOFS_RESULT" = success ] && [ -f proof-downloads/bls-fp-from-bytes64-proof-checks/checked-equal-bls-fp-from-bytes64.json ]; then
  ensure_link_tools
  args+=(--bls-fp-from-bytes64-equal-receipt proof-downloads/bls-fp-from-bytes64-proof-checks/checked-equal-bls-fp-from-bytes64.json)
fi
if [ "$BLS_FP_SQRT_PROOFS_RESULT" = success ] && [ -f proof-downloads/bls-fp-sqrt-proof-checks/checked-equal-bls-fp-sqrt.json ]; then
  ensure_link_tools
  args+=(--bls-fp-sqrt-equal-receipt proof-downloads/bls-fp-sqrt-proof-checks/checked-equal-bls-fp-sqrt.json)
fi
if [ "$BLS_FP6_MUL_V_PROOFS_RESULT" = success ] && [ -f proof-downloads/bls-fp6-mul-v-proof-checks/checked-equal-bls-fp6-mul-v.json ]; then
  ensure_link_tools
  args+=(--bls-fp6-mul-v-equal-receipt proof-downloads/bls-fp6-mul-v-proof-checks/checked-equal-bls-fp6-mul-v.json)
fi
if [ "$BLS_FP6_MUL_PROOFS_RESULT" = success ] && [ -f proof-downloads/bls-fp6-mul-proof-checks/checked-equal-bls-fp6-mul.json ]; then
  ensure_link_tools
  args+=(--bls-fp6-mul-equal-receipt proof-downloads/bls-fp6-mul-proof-checks/checked-equal-bls-fp6-mul.json)
fi
if [ "$BLS_FP12_MUL_PROOFS_RESULT" = success ] && [ -f proof-downloads/bls-fp12-mul-proof-checks/checked-equal-bls-fp12-mul.json ]; then
  ensure_link_tools
  args+=(--bls-fp12-mul-equal-receipt proof-downloads/bls-fp12-mul-proof-checks/checked-equal-bls-fp12-mul.json)
fi
if [ "$BLS_FP12_SQUARE_PROOFS_RESULT" = success ] && [ -f proof-downloads/bls-fp12-square-proof-checks/checked-equal-bls-fp12-square.json ]; then
  ensure_link_tools
  args+=(--bls-fp12-square-equal-receipt proof-downloads/bls-fp12-square-proof-checks/checked-equal-bls-fp12-square.json)
fi
if [ "$BLS_FP12_MUL_LINE_PROOFS_RESULT" = success ] && [ -f proof-downloads/bls-fp12-mul-line-proof-checks/checked-equal-bls-fp12-mul-line.json ]; then
  ensure_link_tools
  args+=(--bls-fp12-mul-line-equal-receipt proof-downloads/bls-fp12-mul-line-proof-checks/checked-equal-bls-fp12-mul-line.json)
fi
if [ "$BLS_FP12_CYCLOTOMIC_SQUARE_PROOFS_RESULT" = success ] && [ -f proof-downloads/bls-fp12-cyclotomic-square-proof-checks/checked-equal-bls-fp12-cyclotomic-square.json ]; then
  ensure_link_tools
  args+=(--bls-fp12-cyclotomic-square-equal-receipt proof-downloads/bls-fp12-cyclotomic-square-proof-checks/checked-equal-bls-fp12-cyclotomic-square.json)
fi
if [ "$BLS_FINAL_EXPONENTIATION_PROOFS_RESULT" = success ] && [ -f proof-downloads/bls-final-exponentiation-proof-checks/checked-equal-bls-final-exponentiation.json ]; then
  ensure_link_tools
  args+=(--bls-final-exponentiation-equal-receipt proof-downloads/bls-final-exponentiation-proof-checks/checked-equal-bls-final-exponentiation.json)
fi
if [ "$KZG_INTERPOLATE_PROOFS_RESULT" = success ] && [ -f proof-downloads/kzg-interpolate-proof-checks/checked-equal-kzg-interpolate.json ]; then
  ensure_link_tools
  args+=(--modular-equal-receipt kzg-interpolate proof-downloads/kzg-interpolate-proof-checks/checked-equal-kzg-interpolate.json)
fi
if [ "$KZG_COMPUTE_VERIFY_CELL_KZG_PROOF_BATCH_CHALLENGE_PROOFS_RESULT" = success ] && [ -f proof-downloads/kzg-compute-verify-cell-kzg-proof-batch-challenge-proof-checks/checked-equal-kzg-compute-verify-cell-kzg-proof-batch-challenge.json ]; then
  ensure_link_tools
  args+=(--modular-equal-receipt kzg-compute-verify-cell-kzg-proof-batch-challenge proof-downloads/kzg-compute-verify-cell-kzg-proof-batch-challenge-proof-checks/checked-equal-kzg-compute-verify-cell-kzg-proof-batch-challenge.json)
fi
if [ "$KZG_COMPUTE_CHALLENGE_PROOFS_RESULT" = success ] && [ -f proof-downloads/kzg-compute-challenge-proof-checks/checked-equal-kzg-compute-challenge.json ]; then
  ensure_link_tools
  args+=(--modular-equal-receipt kzg-compute-challenge proof-downloads/kzg-compute-challenge-proof-checks/checked-equal-kzg-compute-challenge.json)
fi
if [ "$KZG_COMPUTE_BLOB_KZG_PROOF_PROOFS_RESULT" = success ] && [ -f proof-downloads/kzg-compute-blob-kzg-proof-proof-checks/checked-equal-kzg-compute-blob-kzg-proof.json ]; then
  ensure_link_tools
  args+=(--modular-equal-receipt kzg-compute-blob-kzg-proof proof-downloads/kzg-compute-blob-kzg-proof-proof-checks/checked-equal-kzg-compute-blob-kzg-proof.json)
fi
if [ "$KZG_COMPUTE_KZG_PROOF_PROOFS_RESULT" = success ] && [ -f proof-downloads/kzg-compute-kzg-proof-proof-checks/checked-equal-kzg-compute-kzg-proof.json ]; then
  ensure_link_tools
  args+=(--modular-equal-receipt kzg-compute-kzg-proof proof-downloads/kzg-compute-kzg-proof-proof-checks/checked-equal-kzg-compute-kzg-proof.json)
fi
if [ "$KZG_BLOB_TO_KZG_COMMITMENT_PROOFS_RESULT" = success ] && [ -f proof-downloads/kzg-blob-to-kzg-commitment-proof-checks/checked-equal-kzg-blob-to-kzg-commitment.json ]; then
  ensure_link_tools
  args+=(--modular-equal-receipt kzg-blob-to-kzg-commitment proof-downloads/kzg-blob-to-kzg-commitment-proof-checks/checked-equal-kzg-blob-to-kzg-commitment.json)
fi
if [ "$KZG_COMPUTE_CELLS_AND_KZG_PROOFS_PROOFS_RESULT" = success ] && [ -f proof-downloads/kzg-compute-cells-and-kzg-proofs-proof-checks/checked-equal-kzg-compute-cells-and-kzg-proofs.json ]; then
  ensure_link_tools
  args+=(--modular-equal-receipt kzg-compute-cells-and-kzg-proofs proof-downloads/kzg-compute-cells-and-kzg-proofs-proof-checks/checked-equal-kzg-compute-cells-and-kzg-proofs.json)
fi
if [ "$KZG_COMPUTE_CELLS_PROOFS_RESULT" = success ] && [ -f proof-downloads/kzg-compute-cells-proof-checks/checked-equal-kzg-compute-cells.json ]; then
  ensure_link_tools
  args+=(--modular-equal-receipt kzg-compute-cells proof-downloads/kzg-compute-cells-proof-checks/checked-equal-kzg-compute-cells.json)
fi
if [ "$KZG_EXTENDED_CELLS_PROOFS_RESULT" = success ] && [ -f proof-downloads/kzg-extended-cells-proof-checks/checked-equal-kzg-extended-cells.json ]; then
  ensure_link_tools
  args+=(--modular-equal-receipt kzg-extended-cells proof-downloads/kzg-extended-cells-proof-checks/checked-equal-kzg-extended-cells.json)
fi
if [ "$KZG_COSET_FFT_PROOFS_RESULT" = success ] && [ -f proof-downloads/kzg-coset-fft-proof-checks/checked-equal-kzg-coset-fft.json ]; then
  ensure_link_tools
  args+=(--modular-equal-receipt kzg-coset-fft proof-downloads/kzg-coset-fft-proof-checks/checked-equal-kzg-coset-fft.json)
fi
if [ "$KZG_EVAL_TO_COEFF_PROOFS_RESULT" = success ] && [ -f proof-downloads/kzg-eval-to-coeff-proof-checks/checked-equal-kzg-eval-to-coeff.json ]; then
  ensure_link_tools
  args+=(--modular-equal-receipt kzg-eval-to-coeff proof-downloads/kzg-eval-to-coeff-proof-checks/checked-equal-kzg-eval-to-coeff.json)
fi
if [ "$KZG_G1_LINCOMB_PROOFS_RESULT" = success ] && [ -f proof-downloads/kzg-g1-lincomb-proof-checks/checked-equal-kzg-g1-lincomb.json ]; then
  ensure_link_tools
  args+=(--modular-equal-receipt kzg-g1-lincomb proof-downloads/kzg-g1-lincomb-proof-checks/checked-equal-kzg-g1-lincomb.json)
fi
if [ "$KZG_G1_FFT_PROOFS_RESULT" = success ] && [ -f proof-downloads/kzg-g1-fft-proof-checks/checked-equal-kzg-g1-fft.json ]; then
  ensure_link_tools
  args+=(--modular-equal-receipt kzg-g1-fft proof-downloads/kzg-g1-fft-proof-checks/checked-equal-kzg-g1-fft.json)
fi
if [ "$KZG_FFT_PROOFS_RESULT" = success ] && [ -f proof-downloads/kzg-fft-proof-checks/checked-equal-kzg-fft.json ]; then
  ensure_link_tools
  args+=(--modular-equal-receipt kzg-fft proof-downloads/kzg-fft-proof-checks/checked-equal-kzg-fft.json)
fi
if [ "$KZG_FK20_PROOFS_RESULT" = success ] && [ -f proof-downloads/kzg-fk20-proof-checks/checked-equal-kzg-fk20.json ]; then
  ensure_link_tools
  args+=(--modular-equal-receipt kzg-fk20 proof-downloads/kzg-fk20-proof-checks/checked-equal-kzg-fk20.json)
fi
if [ "$KZG_PROOF_IMPL_PROOFS_RESULT" = success ] && [ -f proof-downloads/kzg-proof-impl-proof-checks/checked-equal-kzg-proof-impl.json ]; then
  ensure_link_tools
  args+=(--modular-equal-receipt kzg-proof-impl proof-downloads/kzg-proof-impl-proof-checks/checked-equal-kzg-proof-impl.json)
fi
if [ "$KZG_EVALUATE_PROOFS_RESULT" = success ] && [ -f proof-downloads/kzg-evaluate-proof-checks/checked-equal-kzg-evaluate.json ]; then
  ensure_link_tools
  args+=(--modular-equal-receipt kzg-evaluate proof-downloads/kzg-evaluate-proof-checks/checked-equal-kzg-evaluate.json)
fi
if [ "$KZG_QUOTIENT_IN_DOMAIN_PROOFS_RESULT" = success ] && [ -f proof-downloads/kzg-quotient-in-domain-proof-checks/checked-equal-kzg-quotient-in-domain.json ]; then
  ensure_link_tools
  args+=(--modular-equal-receipt kzg-quotient-in-domain proof-downloads/kzg-quotient-in-domain-proof-checks/checked-equal-kzg-quotient-in-domain.json)
fi
if [ "$KZG_BATCH_INVERSE_PROOFS_RESULT" = success ] && [ -f proof-downloads/kzg-batch-inverse-proof-checks/checked-equal-kzg-batch-inverse.json ]; then
  ensure_link_tools
  args+=(--modular-equal-receipt kzg-batch-inverse proof-downloads/kzg-batch-inverse-proof-checks/checked-equal-kzg-batch-inverse.json)
fi
if [ "$BLS_KEY_CACHE_FILL_PROOFS_RESULT" = success ] && [ -f proof-downloads/bls-key-cache-fill-proof-checks/checked-equal-bls-key-cache-fill.json ]; then
  ensure_link_tools
  args+=(--modular-equal-receipt bls-key-cache-fill proof-downloads/bls-key-cache-fill-proof-checks/checked-equal-bls-key-cache-fill.json)
fi
if [ "$BLS_ETH_AGGREGATE_PUBKEYS_PROOFS_RESULT" = success ] && [ -f proof-downloads/bls-eth-aggregate-pubkeys-proof-checks/checked-equal-bls-eth-aggregate-pubkeys.json ]; then
  ensure_link_tools
  args+=(--modular-equal-receipt bls-eth-aggregate-pubkeys proof-downloads/bls-eth-aggregate-pubkeys-proof-checks/checked-equal-bls-eth-aggregate-pubkeys.json)
fi
if [ "$BLS_AGGREGATE_KEYS_PROOFS_RESULT" = success ] && [ -f proof-downloads/bls-aggregate-keys-proof-checks/checked-equal-bls-aggregate-keys.json ]; then
  ensure_link_tools
  args+=(--modular-equal-receipt bls-aggregate-keys proof-downloads/bls-aggregate-keys-proof-checks/checked-equal-bls-aggregate-keys.json)
fi
if [ "$BLS_SK_TO_PK_PROOFS_RESULT" = success ] && [ -f proof-downloads/bls-sk-to-pk-proof-checks/checked-equal-bls-sk-to-pk.json ]; then
  ensure_link_tools
  args+=(--modular-equal-receipt bls-sk-to-pk proof-downloads/bls-sk-to-pk-proof-checks/checked-equal-bls-sk-to-pk.json)
fi
if [ "$BLS_ISO_MAP_G2_PROOFS_RESULT" = success ] && [ -f proof-downloads/bls-iso-map-g2-proof-checks/checked-equal-bls-iso-map-g2.json ]; then
  ensure_link_tools
  args+=(--modular-equal-receipt bls-iso-map-g2 proof-downloads/bls-iso-map-g2-proof-checks/checked-equal-bls-iso-map-g2.json)
fi
if [ "$BLS_SWU_G_PROOFS_RESULT" = success ] && [ -f proof-downloads/bls-swu-g-proof-checks/checked-equal-bls-swu-g.json ]; then
  ensure_link_tools
  args+=(--bls-swu-g-equal-receipt proof-downloads/bls-swu-g-proof-checks/checked-equal-bls-swu-g.json)
fi
if [ "$BLS_FP12_CYCLOTOMIC_POW_PROOFS_RESULT" = success ] && [ -f proof-downloads/bls-fp12-cyclotomic-pow-proof-checks/checked-equal-bls-fp12-cyclotomic-pow.json ]; then
  ensure_link_tools
  args+=(--bls-fp12-cyclotomic-pow-equal-receipt proof-downloads/bls-fp12-cyclotomic-pow-proof-checks/checked-equal-bls-fp12-cyclotomic-pow.json)
fi
if [ "$BLS_FP12_FROBENIUS_PROOFS_RESULT" = success ] && [ -f proof-downloads/bls-fp12-frobenius-proof-checks/checked-equal-bls-fp12-frobenius.json ]; then
  ensure_link_tools
  args+=(--bls-fp12-frobenius-equal-receipt proof-downloads/bls-fp12-frobenius-proof-checks/checked-equal-bls-fp12-frobenius.json)
fi
if [ "$KZG_FR_CANONICAL_PROOFS_RESULT" = success ] && [ -f proof-downloads/kzg-fr-canonical-proof-checks/checked-equal-kzg-fr-canonical.json ]; then
  ensure_link_tools
  args+=(--kzg-fr-canonical-equal-receipt proof-downloads/kzg-fr-canonical-proof-checks/checked-equal-kzg-fr-canonical.json)
fi
if [ "$KZG_FR_SUB_PROOFS_RESULT" = success ] && [ -f proof-downloads/kzg-fr-sub-proof-checks/checked-equal-kzg-fr-sub.json ]; then
  ensure_link_tools
  args+=(--kzg-fr-sub-equal-receipt proof-downloads/kzg-fr-sub-proof-checks/checked-equal-kzg-fr-sub.json)
fi
if [ "$KZG_FR_ADD_PROOFS_RESULT" = success ] && [ -f proof-downloads/kzg-fr-add-proof-checks/checked-equal-kzg-fr-add.json ]; then
  ensure_link_tools
  args+=(--kzg-fr-add-equal-receipt proof-downloads/kzg-fr-add-proof-checks/checked-equal-kzg-fr-add.json)
fi
if [ "$KZG_FR_MUL_PROOFS_RESULT" = success ] && [ -f proof-downloads/kzg-fr-mul-proof-checks/checked-equal-kzg-fr-mul.json ]; then
  ensure_link_tools
  args+=(--kzg-fr-mul-equal-receipt proof-downloads/kzg-fr-mul-proof-checks/checked-equal-kzg-fr-mul.json)
fi
if [ "$KZG_FR_FROM_DIGEST_PROOFS_RESULT" = success ] && [ -f proof-downloads/kzg-fr-from-digest-proof-checks/checked-equal-kzg-fr-from-digest.json ]; then
  ensure_link_tools
  args+=(--kzg-fr-from-digest-equal-receipt proof-downloads/kzg-fr-from-digest-proof-checks/checked-equal-kzg-fr-from-digest.json)
fi
if [ "$KZG_FR_INVERSE_PROOFS_RESULT" = success ] && [ -f proof-downloads/kzg-fr-inverse-proof-checks/checked-equal-kzg-fr-inverse.json ]; then
  ensure_link_tools
  args+=(--kzg-fr-inverse-equal-receipt proof-downloads/kzg-fr-inverse-proof-checks/checked-equal-kzg-fr-inverse.json)
fi
if [ "$KZG_ROOTS_OF_UNITY_PROOFS_RESULT" = success ] && [ -f proof-downloads/kzg-roots-of-unity-proof-checks/checked-equal-kzg-roots-of-unity.json ]; then
  ensure_link_tools
  args+=(--kzg-roots-of-unity-equal-receipt proof-downloads/kzg-roots-of-unity-proof-checks/checked-equal-kzg-roots-of-unity.json)
fi
if [ "$KZG_SHIFT_VALS_PROOFS_RESULT" = success ] && [ -f proof-downloads/kzg-shift-vals-proof-checks/checked-equal-kzg-shift-vals.json ]; then
  ensure_link_tools
  args+=(--kzg-shift-vals-equal-receipt proof-downloads/kzg-shift-vals-proof-checks/checked-equal-kzg-shift-vals.json)
fi
if [ "$KZG_FR_POW_PROOFS_RESULT" = success ] && [ -f proof-downloads/kzg-fr-pow-proof-checks/checked-equal-kzg-fr-pow.json ]; then
  ensure_link_tools
  args+=(--kzg-fr-pow-equal-receipt proof-downloads/kzg-fr-pow-proof-checks/checked-equal-kzg-fr-pow.json)
fi
if [ "$KZG_FR_TO_BYTES_PROOFS_RESULT" = success ] && [ -f proof-downloads/kzg-fr-to-bytes-proof-checks/checked-equal-kzg-fr-to-bytes.json ]; then
  ensure_link_tools
  args+=(--kzg-fr-to-bytes-equal-receipt proof-downloads/kzg-fr-to-bytes-proof-checks/checked-equal-kzg-fr-to-bytes.json)
fi
if [ "$KZG_FR_FROM_BYTES_PROOFS_RESULT" = success ] && [ -f proof-downloads/kzg-fr-from-bytes-proof-checks/checked-equal-kzg-fr-from-bytes.json ]; then
  ensure_link_tools
  args+=(--kzg-fr-from-bytes-equal-receipt proof-downloads/kzg-fr-from-bytes-proof-checks/checked-equal-kzg-fr-from-bytes.json)
fi
if [ "$BLS_SECRET_KEY_PROOFS_RESULT" = success ] && [ -f proof-downloads/bls-secret-key-proof-checks/checked-equal-bls-secret-key.json ]; then
  ensure_link_tools
  args+=(--bls-secret-key-equal-receipt proof-downloads/bls-secret-key-proof-checks/checked-equal-bls-secret-key.json)
fi
if [ "$KZG_BLOB_TO_POLY_PROOFS_RESULT" = success ] && [ -f proof-downloads/kzg-blob-to-poly-proof-checks/checked-equal-kzg-blob-to-poly.json ]; then
  ensure_link_tools
  args+=(--kzg-blob-to-poly-equal-receipt proof-downloads/kzg-blob-to-poly-proof-checks/checked-equal-kzg-blob-to-poly.json)
fi
if [ "$KZG_CHALLENGE_PROOFS_RESULT" = success ] && [ -f proof-downloads/kzg-challenge-proof-checks/checked-equal-kzg-challenge.json ]; then
  ensure_link_tools
  args+=(--kzg-challenge-equal-receipt proof-downloads/kzg-challenge-proof-checks/checked-equal-kzg-challenge.json)
fi
if [ "$KZG_CELL_CHALLENGE_PROOFS_RESULT" = success ] && [ -f proof-downloads/kzg-cell-challenge-proof-checks/checked-equal-kzg-cell-challenge.json ]; then
  ensure_link_tools
  args+=(--kzg-cell-challenge-equal-receipt proof-downloads/kzg-cell-challenge-proof-checks/checked-equal-kzg-cell-challenge.json)
fi
if [ "$KZG_FR_FROM_U64_PROOFS_RESULT" = success ] && [ -f proof-downloads/kzg-fr-from-u64-proof-checks/checked-equal-kzg-fr-from-u64.json ]; then
  ensure_link_tools
  args+=(--kzg-fr-from-u64-equal-receipt proof-downloads/kzg-fr-from-u64-proof-checks/checked-equal-kzg-fr-from-u64.json)
fi
if [ "$KZG_FR_NEG_PROOFS_RESULT" = success ] && [ -f proof-downloads/kzg-fr-neg-proof-checks/checked-equal-kzg-fr-neg.json ]; then
  ensure_link_tools
  args+=(--kzg-fr-neg-equal-receipt proof-downloads/kzg-fr-neg-proof-checks/checked-equal-kzg-fr-neg.json)
fi
if [ "$KZG_DOMAIN_PROOFS_RESULT" = success ] && [ -f proof-downloads/kzg-domain-proof-checks/checked-equal-kzg-domain.json ]; then
  ensure_link_tools
  args+=(--kzg-domain-equal-receipt proof-downloads/kzg-domain-proof-checks/checked-equal-kzg-domain.json)
fi
if [ "$KZG_BIT_REVERSAL_PROOFS_RESULT" = success ] && [ -f proof-downloads/kzg-bit-reversal-proof-checks/checked-equal-kzg-bit-reversal.json ]; then
  ensure_link_tools
  args+=(--kzg-bit-reversal-equal-receipt proof-downloads/kzg-bit-reversal-proof-checks/checked-equal-kzg-bit-reversal.json)
fi
if [ "$X25519_ADD_PROOFS_RESULT" = success ] && [ -f proof-downloads/x25519-add-proof-checks/checked-equal-x25519-add.json ]; then
  export PATH="/usr/lib/llvm-18/bin:$PATH"
  if ! command -v llvm-nm || ! command -v llvm-objdump || ! command -v ld.lld ||
  ! command -v ld64.lld || ! command -v lld-link; then
    bash tests/runner/install_ci_cross_tools.sh
  fi
  args+=(--x25519-add-equal-receipt proof-downloads/x25519-add-proof-checks/checked-equal-x25519-add.json)
fi
if [ "$X25519_ADD_PROOFS_RESULT" = success ] && [ -f proof-downloads/x25519-add-proof-checks/checked-equal-ed25519-fe-add.json ]; then
  export PATH="/usr/lib/llvm-18/bin:$PATH"
  if ! command -v llvm-nm || ! command -v llvm-objdump || ! command -v ld.lld ||
  ! command -v ld64.lld || ! command -v lld-link; then
    bash tests/runner/install_ci_cross_tools.sh
  fi
  args+=(--ed25519-fe-add-equal-receipt proof-downloads/x25519-add-proof-checks/checked-equal-ed25519-fe-add.json)
fi
if [ "$X25519_ADD_PROOFS_RESULT" = success ] && [ -f proof-downloads/x25519-add-proof-checks/checked-equal-ed25519-fe-freeze.json ]; then
  export PATH="/usr/lib/llvm-18/bin:$PATH"
  if ! command -v llvm-nm || ! command -v llvm-objdump || ! command -v ld.lld ||
  ! command -v ld64.lld || ! command -v lld-link; then
    bash tests/runner/install_ci_cross_tools.sh
  fi
  args+=(--ed25519-fe-freeze-equal-receipt proof-downloads/x25519-add-proof-checks/checked-equal-ed25519-fe-freeze.json)
fi
for proof in x25519-sub ed25519-fe-sub; do
  case "$proof" in
    x25519-sub) job=x25519-sub; result="$X25519_SUB_PROOFS_RESULT" ;;
    ed25519-fe-sub) job=curve25519-sub; result="$CURVE25519_SUB_PROOFS_RESULT" ;;
  esac
  receipt="proof-downloads/${job}-proof-checks/checked-equal-${proof}.json"
  if [ "$result" = success ] && [ -f "$receipt" ]; then
    export PATH="/usr/lib/llvm-18/bin:$PATH"
    if ! command -v llvm-nm || ! command -v llvm-objdump || ! command -v ld64.lld; then
      bash tests/runner/install_ci_cross_tools.sh
    fi
    args+=("--${proof}-equal-receipt" "$receipt")
  fi
done
if [ "$MODULAR_ADD_PROOFS_RESULT" = success ]; then
  export PATH="/usr/lib/llvm-18/bin:$PATH"
  if ! command -v llvm-nm || ! command -v llvm-objdump || ! command -v ld.lld ||
    ! command -v ld64.lld || ! command -v lld-link; then
    bash tests/runner/install_ci_cross_tools.sh
  fi
  for proof in p256-mod-add secp256k1-mod-add ed25519-scalar-add; do
    receipt="proof-downloads/modular-add-proofs/checked-equal-${proof}.json"
    if [ -f "$receipt" ]; then
      args+=(--modular-equal-receipt "$proof" "$receipt")
    fi
  done
fi
if [ "$MODULAR_SUB_PROOFS_RESULT" = success ]; then
  export PATH="/usr/lib/llvm-18/bin:$PATH"
  if ! command -v llvm-nm || ! command -v llvm-objdump || ! command -v ld.lld ||
    ! command -v ld64.lld || ! command -v lld-link; then
    bash tests/runner/install_ci_cross_tools.sh
  fi
  for proof in p256-mod-sub secp256k1-mod-sub; do
    receipt="proof-downloads/modular-sub-proofs/checked-equal-${proof}.json"
    if [ -f "$receipt" ]; then
      args+=(--modular-equal-receipt "$proof" "$receipt")
    fi
  done
fi
if [ "$X25519_MUL_A24_PROOFS_RESULT" = success ] && [ -f proof-downloads/x25519-mul-a24-proof-checks/checked-equal-x25519-mul-a24.json ]; then
  export PATH="/usr/lib/llvm-18/bin:$PATH"
  if ! command -v llvm-nm || ! command -v llvm-objdump || ! command -v ld64.lld; then
    bash tests/runner/install_ci_cross_tools.sh
  fi
  args+=(--x25519-mul-a24-equal-receipt proof-downloads/x25519-mul-a24-proof-checks/checked-equal-x25519-mul-a24.json)
fi
if [ "$X25519_MUL_PROOFS_RESULT" = success ] && [ -f proof-downloads/x25519-mul-proof-checks/checked-equal-x25519-mul.json ]; then
  export PATH="/usr/lib/llvm-18/bin:$PATH"
  if ! command -v llvm-nm || ! command -v llvm-objdump || ! command -v ld64.lld; then
    bash tests/runner/install_ci_cross_tools.sh
  fi
  args+=(--x25519-mul-equal-receipt proof-downloads/x25519-mul-proof-checks/checked-equal-x25519-mul.json)
fi
if [ "$X25519_INVERT_PROOFS_RESULT" = success ] && [ -f proof-downloads/x25519-invert-proof-checks/checked-equal-x25519-invert.json ]; then
  export PATH="/usr/lib/llvm-18/bin:$PATH"
  if ! command -v llvm-nm || ! command -v llvm-objdump || ! command -v ld64.lld; then
    bash tests/runner/install_ci_cross_tools.sh
  fi
  args+=(--x25519-invert-equal-receipt proof-downloads/x25519-invert-proof-checks/checked-equal-x25519-invert.json)
fi
if [ "$X25519_PROOFS_RESULT" = success ] && [ -f proof-downloads/x25519-proof-checks/checked-equal-x25519.json ]; then
  export PATH="/usr/lib/llvm-18/bin:$PATH"
  if ! command -v llvm-nm || ! command -v llvm-objdump || ! command -v ld64.lld; then
    bash tests/runner/install_ci_cross_tools.sh
  fi
  args+=(--x25519-equal-receipt proof-downloads/x25519-proof-checks/checked-equal-x25519.json)
fi
if [ "$ED25519_SCALAR_MUL_PROOFS_RESULT" = success ] && [ -f proof-downloads/ed25519-scalar-mul-proof-checks/checked-equal-ed25519-scalar-mul.json ]; then
  export PATH="/usr/lib/llvm-18/bin:$PATH"
  if ! command -v llvm-nm || ! command -v llvm-objdump || ! command -v ld64.lld; then
    bash tests/runner/install_ci_cross_tools.sh
  fi
  args+=(--ed25519-scalar-mul-equal-receipt proof-downloads/ed25519-scalar-mul-proof-checks/checked-equal-ed25519-scalar-mul.json)
fi
if [ "$ED25519_SCALAR_REDUCE_PROOFS_RESULT" = success ] && [ -f proof-downloads/ed25519-scalar-reduce-proof-checks/checked-equal-ed25519-scalar-reduce.json ]; then
  export PATH="/usr/lib/llvm-18/bin:$PATH"
  if ! command -v llvm-nm || ! command -v llvm-objdump || ! command -v ld64.lld; then
    bash tests/runner/install_ci_cross_tools.sh
  fi
  args+=(--ed25519-scalar-reduce-equal-receipt proof-downloads/ed25519-scalar-reduce-proof-checks/checked-equal-ed25519-scalar-reduce.json)
fi
if [ "$ED25519_FE_POW_PROOFS_RESULT" = success ] && [ -f proof-downloads/ed25519-fe-pow-proof-checks/checked-equal-ed25519-fe-pow.json ]; then
  export PATH="/usr/lib/llvm-18/bin:$PATH"
  if ! command -v llvm-nm || ! command -v llvm-objdump || ! command -v ld64.lld; then
    bash tests/runner/install_ci_cross_tools.sh
  fi
  args+=(--ed25519-fe-pow-equal-receipt proof-downloads/ed25519-fe-pow-proof-checks/checked-equal-ed25519-fe-pow.json)
fi
if [ "$ED25519_POINT_ENCODE_PROOFS_RESULT" = success ] && [ -f proof-downloads/ed25519-point-encode-proof-checks/checked-equal-ed25519-point-encode.json ]; then
  export PATH="/usr/lib/llvm-18/bin:$PATH"
  if ! command -v llvm-nm || ! command -v llvm-objdump || ! command -v ld64.lld; then
    bash tests/runner/install_ci_cross_tools.sh
  fi
  args+=(--ed25519-point-encode-equal-receipt proof-downloads/ed25519-point-encode-proof-checks/checked-equal-ed25519-point-encode.json)
fi
if [ "$ED25519_POINT_DOUBLE_PROOFS_RESULT" = success ] && [ -f proof-downloads/ed25519-point-double-proof-checks/checked-equal-ed25519-point-double.json ]; then
  export PATH="/usr/lib/llvm-18/bin:$PATH"
  if ! command -v llvm-nm || ! command -v llvm-objdump || ! command -v ld64.lld; then
    bash tests/runner/install_ci_cross_tools.sh
  fi
  args+=(--ed25519-point-double-equal-receipt proof-downloads/ed25519-point-double-proof-checks/checked-equal-ed25519-point-double.json)
fi
if [ "$ED25519_POINT_ADD_PROOFS_RESULT" = success ] && [ -f proof-downloads/ed25519-point-add-proof-checks/checked-equal-ed25519-point-add.json ]; then
  export PATH="/usr/lib/llvm-18/bin:$PATH"
  if ! command -v llvm-nm || ! command -v llvm-objdump || ! command -v ld64.lld; then
    bash tests/runner/install_ci_cross_tools.sh
  fi
  args+=(--ed25519-point-add-equal-receipt proof-downloads/ed25519-point-add-proof-checks/checked-equal-ed25519-point-add.json)
fi
if [ "$ED25519_POINT_MUL_PROOFS_RESULT" = success ] && [ -f proof-downloads/ed25519-point-mul-proof-checks/checked-equal-ed25519-point-mul.json ]; then
  export PATH="/usr/lib/llvm-18/bin:$PATH"
  if ! command -v llvm-nm || ! command -v llvm-objdump || ! command -v ld64.lld; then
    bash tests/runner/install_ci_cross_tools.sh
  fi
  args+=(--ed25519-point-mul-equal-receipt proof-downloads/ed25519-point-mul-proof-checks/checked-equal-ed25519-point-mul.json)
fi
if [ "$ED25519_POINT_DECODE_PROOFS_RESULT" = success ] && [ -f proof-downloads/ed25519-point-decode-proof-checks/checked-equal-ed25519-point-decode.json ]; then
  export PATH="/usr/lib/llvm-18/bin:$PATH"
  if ! command -v llvm-nm || ! command -v llvm-objdump || ! command -v ld64.lld; then
    bash tests/runner/install_ci_cross_tools.sh
  fi
  args+=(--ed25519-point-decode-equal-receipt proof-downloads/ed25519-point-decode-proof-checks/checked-equal-ed25519-point-decode.json)
fi
if [ "$ED25519_PUBLIC_KEY_PROOFS_RESULT" = success ] && [ -f proof-downloads/ed25519-public-key-proof-checks/checked-equal-ed25519-public-key.json ]; then
  export PATH="/usr/lib/llvm-18/bin:$PATH"
  if ! command -v llvm-nm || ! command -v llvm-objdump || ! command -v ld64.lld; then
    bash tests/runner/install_ci_cross_tools.sh
  fi
  args+=(--ed25519-public-key-equal-receipt proof-downloads/ed25519-public-key-proof-checks/checked-equal-ed25519-public-key.json)
fi
if [ "$ED25519_HASH_PROOFS_RESULT" = success ] && [ -f proof-downloads/ed25519-hash-proof-checks/checked-equal-ed25519-hash.json ]; then
  export PATH="/usr/lib/llvm-18/bin:$PATH"
  if ! command -v llvm-nm || ! command -v llvm-objdump || ! command -v ld64.lld; then
    bash tests/runner/install_ci_cross_tools.sh
  fi
  args+=(--ed25519-hash-equal-receipt proof-downloads/ed25519-hash-proof-checks/checked-equal-ed25519-hash.json)
fi
if [ "$ED25519_SIGN_PROOFS_RESULT" = success ] && [ -f proof-downloads/ed25519-sign-proof-checks/checked-equal-ed25519-sign.json ]; then
  export PATH="/usr/lib/llvm-18/bin:$PATH"
  if ! command -v llvm-nm || ! command -v llvm-objdump || ! command -v ld64.lld; then
    bash tests/runner/install_ci_cross_tools.sh
  fi
  args+=(--ed25519-sign-equal-receipt proof-downloads/ed25519-sign-proof-checks/checked-equal-ed25519-sign.json)
fi
if [ "$ED25519_VERIFY_PROOFS_RESULT" = success ] && [ -f proof-downloads/ed25519-verify-proof-checks/checked-equal-ed25519-verify.json ]; then
  export PATH="/usr/lib/llvm-18/bin:$PATH"
  if ! command -v llvm-nm || ! command -v llvm-objdump || ! command -v ld64.lld; then
    bash tests/runner/install_ci_cross_tools.sh
  fi
  args+=(--ed25519-verify-equal-receipt proof-downloads/ed25519-verify-proof-checks/checked-equal-ed25519-verify.json)
fi
if [ "$ED25519_EXPAND_PROOFS_RESULT" = success ] && [ -f proof-downloads/ed25519-expand-proof-checks/checked-equal-ed25519-expand.json ]; then
  export PATH="/usr/lib/llvm-18/bin:$PATH"
  if ! command -v llvm-nm || ! command -v llvm-objdump || ! command -v ld64.lld; then
    bash tests/runner/install_ci_cross_tools.sh
  fi
  args+=(--ed25519-expand-equal-receipt proof-downloads/ed25519-expand-proof-checks/checked-equal-ed25519-expand.json)
fi
if [ "$HMAC_KEY_EQUAL_PROOFS_RESULT" = success ] && [ -f proof-downloads/hmac-key-equal-proof-checks/checked-equal-hmac-key.json ]; then
  export PATH="/usr/lib/llvm-18/bin:$PATH"
  if ! command -v llvm-nm || ! command -v llvm-objdump || ! command -v ld64.lld; then
    bash tests/runner/install_ci_cross_tools.sh
  fi
  args+=(--hmac-key-equal-receipt proof-downloads/hmac-key-equal-proof-checks/checked-equal-hmac-key.json)
fi
if [ "$HMAC_FINISH_EQUAL_PROOFS_RESULT" = success ] && [ -f proof-downloads/hmac-finish-equal-proof-checks/checked-equal-hmac-finish.json ]; then
  export PATH="/usr/lib/llvm-18/bin:$PATH"
  if ! command -v llvm-nm || ! command -v llvm-objdump || ! command -v ld64.lld; then
    bash tests/runner/install_ci_cross_tools.sh
  fi
  args+=(--hmac-finish-equal-receipt proof-downloads/hmac-finish-equal-proof-checks/checked-equal-hmac-finish.json)
fi
if [ "$HMAC_ENTRY_EQUAL_PROOFS_RESULT" = success ] && [ -f proof-downloads/hmac-entry-equal-proof-checks/checked-equal-hmac-entry.json ]; then
  export PATH="/usr/lib/llvm-18/bin:$PATH"
  if ! command -v llvm-nm || ! command -v llvm-objdump || ! command -v ld64.lld; then
    bash tests/runner/install_ci_cross_tools.sh
  fi
  args+=(--hmac-entry-equal-receipt proof-downloads/hmac-entry-equal-proof-checks/checked-equal-hmac-entry.json)
fi
if [ "$AES128_SBOX_EQUAL_PROOFS_RESULT" = success ] && [ -f proof-downloads/aes128-sbox-equal-proof-checks/checked-equal-aes128-sbox.json ]; then
  export PATH="/usr/lib/llvm-18/bin:$PATH"
  if ! command -v llvm-nm || ! command -v llvm-objdump || ! command -v ld64.lld; then
    bash tests/runner/install_ci_cross_tools.sh
  fi
  args+=(--aes128-sbox-equal-receipt proof-downloads/aes128-sbox-equal-proof-checks/checked-equal-aes128-sbox.json)
fi
if [ "$AES128_BITSLICE_EQUAL_PROOFS_RESULT" = success ] && [ -f proof-downloads/aes128-bitslice-equal-proof-checks/checked-equal-aes128-bitslice.json ]; then
  export PATH="/usr/lib/llvm-18/bin:$PATH"
  if ! command -v llvm-nm || ! command -v llvm-objdump || ! command -v ld64.lld; then
    bash tests/runner/install_ci_cross_tools.sh
  fi
  args+=(--aes128-bitslice-equal-receipt proof-downloads/aes128-bitslice-equal-proof-checks/checked-equal-aes128-bitslice.json)
fi
if [ "$AES128_MIX_EQUAL_PROOFS_RESULT" = success ] && [ -f proof-downloads/aes128-mix-equal-proof-checks/checked-equal-aes128-mix.json ]; then
  export PATH="/usr/lib/llvm-18/bin:$PATH"
  if ! command -v llvm-nm || ! command -v llvm-objdump || ! command -v ld64.lld; then
    bash tests/runner/install_ci_cross_tools.sh
  fi
  args+=(--aes128-mix-equal-receipt proof-downloads/aes128-mix-equal-proof-checks/checked-equal-aes128-mix.json)
fi
if [ "$AES128_ENCRYPT4_EQUAL_PROOFS_RESULT" = success ] && [ -f proof-downloads/aes128-encrypt4-equal-proof-checks/checked-equal-aes128-encrypt4.json ]; then
  export PATH="/usr/lib/llvm-18/bin:$PATH"
  if ! command -v llvm-nm || ! command -v llvm-objdump || ! command -v ld64.lld; then
    bash tests/runner/install_ci_cross_tools.sh
  fi
  args+=(--aes128-encrypt4-equal-receipt proof-downloads/aes128-encrypt4-equal-proof-checks/checked-equal-aes128-encrypt4.json)
fi
if [ "$AES128_EXPAND_EQUAL_PROOFS_RESULT" = success ] && [ -f proof-downloads/aes128-expand-equal-proof-checks/checked-equal-aes128-expand.json ]; then
  export PATH="/usr/lib/llvm-18/bin:$PATH"
  if ! command -v llvm-nm || ! command -v llvm-objdump || ! command -v ld64.lld; then
    bash tests/runner/install_ci_cross_tools.sh
  fi
  args+=(--aes128-expand-equal-receipt proof-downloads/aes128-expand-equal-proof-checks/checked-equal-aes128-expand.json)
fi
if [ "$SHA256_EQUAL_PROOFS_RESULT" = success ] && [ -f proof-downloads/sha256-equal-proof-checks/checked-equal-sha256.json ]; then
  args+=(--sha256-equal-receipt proof-downloads/sha256-equal-proof-checks/checked-equal-sha256.json)
fi
if [ "$SHA512_ONE_SHOT_PROOFS_RESULT" = success ] && [ -f proof-downloads/sha512-one-shot-proof-checks/checked-equal-sha512-one-shot.json ]; then
  export PATH="/usr/lib/llvm-18/bin:$PATH"
  if ! command -v llvm-nm || ! command -v llvm-objdump || ! command -v ld64.lld; then
    bash tests/runner/install_ci_cross_tools.sh
  fi
  args+=(--sha512-one-shot-equal-receipt proof-downloads/sha512-one-shot-proof-checks/checked-equal-sha512-one-shot.json)
fi
if [ "$SHA512_BLOCKS_PROOFS_RESULT" = success ] && [ -f proof-downloads/sha512-blocks-proof-checks/checked-equal-sha512-blocks.json ]; then
  export PATH="/usr/lib/llvm-18/bin:$PATH"
  if ! command -v llvm-nm || ! command -v llvm-objdump || ! command -v ld64.lld; then
    bash tests/runner/install_ci_cross_tools.sh
  fi
  args+=(--sha512-blocks-equal-receipt proof-downloads/sha512-blocks-proof-checks/checked-equal-sha512-blocks.json)
fi
if [ "$X25519_MUL_PROOFS_RESULT" = success ] && [ -f proof-downloads/x25519-mul-proof-checks/checked-equal-ed25519-fe-mul.json ]; then
  export PATH="/usr/lib/llvm-18/bin:$PATH"
  if ! command -v llvm-nm || ! command -v llvm-objdump || ! command -v ld64.lld; then
    bash tests/runner/install_ci_cross_tools.sh
  fi
  args+=(--ed25519-fe-mul-equal-receipt proof-downloads/x25519-mul-proof-checks/checked-equal-ed25519-fe-mul.json)
fi
