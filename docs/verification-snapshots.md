# Formal verification by proof commit

**111 of 217 functions** have a checked `equal` receipt covering all 13 build profiles at the linked commits. The remaining 106 functions are pending in this review.

This inventory covers the [source history through `663607c7`](https://github.com/bitminetech/asm-crypto/commit/663607c7e162c0411e85070f634dadbd6f02ce03). Each result belongs to the exact source and build recorded in its receipt. Changes to the proof, its dependencies or the linked image require a fresh check before a result applies to another build. The [CI heatmap](../README.md) reports the separate results generated from the reference tables.

The 13 profiles cover baseline and accelerated builds for ARM64 and x86-64 on Linux, macOS and Windows, plus RV64 on Linux. A profile records a linked-image check. It does not imply that native vectors ran on that OS.

The [December 7 CI report](https://github.com/bitminetech/asm-crypto/blob/16621d9377bae5910fad6dd2ef58a70d9a424311/README.md) listed 116 functions on all three ISAs. This inventory includes 28 names absent from that list, including replacements with new names. The two reports overlap and use different builds.

## Coverage by section

| Reference | Checked | Pending | Total |
|---|---:|---:|---:|
| [aes](reference/aes.md) | 4 | 1 | 5 |
| [bls-signatures](reference/bls-signatures.md) | 2 | 14 | 16 |
| [bls12-381](reference/bls12-381.md) | 38 | 22 | 60 |
| [chacha20](reference/chacha20.md) | 2 | 0 | 2 |
| [chacha20-poly1305](reference/chacha20-poly1305.md) | 2 | 0 | 2 |
| [ctr](reference/ctr.md) | 0 | 2 | 2 |
| [ed25519](reference/ed25519.md) | 18 | 0 | 18 |
| [gcm](reference/gcm.md) | 0 | 3 | 3 |
| [hash-to-curve](reference/hash-to-curve.md) | 4 | 9 | 13 |
| [hkdf](reference/hkdf.md) | 2 | 0 | 2 |
| [hmac](reference/hmac.md) | 3 | 0 | 3 |
| [keccak-256](reference/keccak-256.md) | 1 | 0 | 1 |
| [kzg](reference/kzg.md) | 16 | 15 | 31 |
| [kzg-cells](reference/kzg-cells.md) | 2 | 13 | 15 |
| [p256](reference/p256.md) | 0 | 13 | 13 |
| [poly1305](reference/poly1305.md) | 4 | 0 | 4 |
| [secp256k1](reference/secp256k1.md) | 0 | 14 | 14 |
| [sha-256](reference/sha-256.md) | 1 | 0 | 1 |
| [sha-512](reference/sha-512.md) | 5 | 0 | 5 |
| [x25519](reference/x25519.md) | 7 | 0 | 7 |
| **Total** | **111** | **106** | **217** |

## Recorded proofs

The SHA-256 digest identifies the checked JSON receipt. Each function links to its contract and each commit links to the source used for the proof.

| Function | Proof commit | Receipt SHA-256 |
|---|---|---|
| [`crypto_aes128_bitslice`](reference/aes.md#function-crypto_aes128_bitslice) | [`b7de311e18`](https://github.com/bitminetech/asm-crypto/commit/b7de311e1854b8f04815d01bc52e0b2da4a6e510) | `bd7c6f393d8972e5cd08232012115b15ec5a98b110cfbdc2a7bb334616335e7a` |
| [`crypto_aes128_expand`](reference/aes.md#function-crypto_aes128_expand) | [`b7de311e18`](https://github.com/bitminetech/asm-crypto/commit/b7de311e1854b8f04815d01bc52e0b2da4a6e510) | `819cfee28431c372035d6a60385193961c799179bff32c864ea82d0a61a96759` |
| [`crypto_aes128_mix`](reference/aes.md#function-crypto_aes128_mix) | [`b7de311e18`](https://github.com/bitminetech/asm-crypto/commit/b7de311e1854b8f04815d01bc52e0b2da4a6e510) | `76fb465128958db0e8846aa436b4d1aebc4534874244a5104d44d21a3c4a3e88` |
| [`crypto_aes128_sbox`](reference/aes.md#function-crypto_aes128_sbox) | [`b7de311e18`](https://github.com/bitminetech/asm-crypto/commit/b7de311e1854b8f04815d01bc52e0b2da4a6e510) | `dcdaf805e71732ffb0ad1ade29d20ef1bf8e6122864465beb1cc164cec64128b` |
| [`crypto_bls_fp12_conjugate`](reference/bls12-381.md#function-crypto_bls_fp12_conjugate) | [`2644f662ed`](https://github.com/bitminetech/asm-crypto/commit/2644f662ed0b15aa57973867e38a4026704a22d0) | `81eb8d89796935b853d85b2d9a20802b3c320e15fea83a7295513e6588b27aca` |
| [`crypto_bls_fp2_add`](reference/bls12-381.md#function-crypto_bls_fp2_add) | [`962806a486`](https://github.com/bitminetech/asm-crypto/commit/962806a486c94d7c0d18f81fd5861f1c561330c8) | `e9c51d75319969b6eb9c70a882c8b0189dbee10da1c42d70f229f843ead76913` |
| [`crypto_bls_fp2_inverse`](reference/bls12-381.md#function-crypto_bls_fp2_inverse) | [`ea14b457d5`](https://github.com/bitminetech/asm-crypto/commit/ea14b457d5c84de8aec5732682cdd4dba2fa66ea) | `67d70b4c06f2e64980db8382bfa28c67e32eef98e859062775688f29f19398c4` |
| [`crypto_bls_fp2_mul`](reference/bls12-381.md#function-crypto_bls_fp2_mul) | [`a5f2911065`](https://github.com/bitminetech/asm-crypto/commit/a5f2911065ce190c92bc9f465a60129a5670772c) | `6a2158318253044536afd99f7da796e66ac0afc014e36f3b03ec02cd0462460d` |
| [`crypto_bls_fp2_mul_fp`](reference/bls12-381.md#function-crypto_bls_fp2_mul_fp) | [`634d68fa98`](https://github.com/bitminetech/asm-crypto/commit/634d68fa989d29d3356e167d8aa49b36fe2fe298) | `e83c2090dd41a2b9a41b6999cf252470704345792e0c31c8d8ced35271af4a78` |
| [`crypto_bls_fp2_mul_nr`](reference/bls12-381.md#function-crypto_bls_fp2_mul_nr) | [`ce5eaadd94`](https://github.com/bitminetech/asm-crypto/commit/ce5eaadd945e88f0dba93b668eb73f057bb2c6fb) | `649568d27c661a2c2926205296c63aa9579c1ee280fbd961e697f8ea64c3491b` |
| [`crypto_bls_fp2_neg`](reference/bls12-381.md#function-crypto_bls_fp2_neg) | [`d73f29c544`](https://github.com/bitminetech/asm-crypto/commit/d73f29c544aeb22beaecae4c2f5e9ae65f2d7d88) | `302cb9e84160ca9db50985508ef4b27b16982ce6701720d95ef08a97c349a801` |
| [`crypto_bls_fp2_sgn0`](reference/hash-to-curve.md#function-crypto_bls_fp2_sgn0) | [`12526ed270`](https://github.com/bitminetech/asm-crypto/commit/12526ed2708256fb056d7a5ce6732d842b51b5e6) | `89a89549e45309a29daeb23ceccd34444bc77833223c38e3122cb0844989d8ab` |
| [`crypto_bls_fp2_sign_bit`](reference/bls12-381.md#function-crypto_bls_fp2_sign_bit) | [`8cd96734f4`](https://github.com/bitminetech/asm-crypto/commit/8cd96734f4cc102361a3df274277e10b5e0869a1) | `14875fd3dd5a9c3ee3932d56cbbef16935f6c2722ae501512a5676aee00365e5` |
| [`crypto_bls_fp2_square`](reference/bls12-381.md#function-crypto_bls_fp2_square) | [`a90f8c01ed`](https://github.com/bitminetech/asm-crypto/commit/a90f8c01ed6e70ddc27d6069e753ff4c6937d051) | `51357e5ffb5146f0489081cdb333cd7cf3ff1a58da8c172087ae3bafd9cc799e` |
| [`crypto_bls_fp2_sub`](reference/bls12-381.md#function-crypto_bls_fp2_sub) | [`63614d4790`](https://github.com/bitminetech/asm-crypto/commit/63614d4790a39d9581adc6d0c1c30ba590dd6177) | `c609c95624f3f92c3989621053ab5123de4f4726a77d6bd1245e1a50558d37da` |
| [`crypto_bls_fp6_add`](reference/bls12-381.md#function-crypto_bls_fp6_add) | [`5391443816`](https://github.com/bitminetech/asm-crypto/commit/5391443816f442010875358c0e38bf4b50d2eb37) | `ca32ba3bfed00016732bfa3988961fde52831458180a934e04ab1182b37a1eeb` |
| [`crypto_bls_fp6_mul_v`](reference/bls12-381.md#function-crypto_bls_fp6_mul_v) | [`88b89e3059`](https://github.com/bitminetech/asm-crypto/commit/88b89e3059f6d9af517b7596f44f3d71f946d684) | `185d8e95adb17ae64105c4e1ae81d38c898e37519d17eed796c421280ca85b63` |
| [`crypto_bls_fp6_neg`](reference/bls12-381.md#function-crypto_bls_fp6_neg) | [`633ac0cb0e`](https://github.com/bitminetech/asm-crypto/commit/633ac0cb0e97f5be3dc5e8e29b69f9e19f8c1227) | `73b470cfab21c2e1d9fdf8aa0ac76a089654de353c6fb676c6685a77bbf0f4e6` |
| [`crypto_bls_fp6_sub`](reference/bls12-381.md#function-crypto_bls_fp6_sub) | [`8fb57f9837`](https://github.com/bitminetech/asm-crypto/commit/8fb57f98375ba90de43af4f6a5e9484093c5e851) | `6fe5a07267301e6517c11ad8c4f68fb9c9191865382c4483ec8069ba63a2101e` |
| [`crypto_bls_fp_add_standard`](reference/bls12-381.md#function-crypto_bls_fp_add_standard) | [`19aeda0ccf`](https://github.com/bitminetech/asm-crypto/commit/19aeda0ccf39aaf6f64aa091eda2a0e88b5a8c7d) | `08458be572223f04f607b495f41b3557b1278a9e9123af0fde9b22e0f32ecd7d` |
| [`crypto_bls_fp_canonical`](reference/bls12-381.md#function-crypto_bls_fp_canonical) | [`7f811e6652`](https://github.com/bitminetech/asm-crypto/commit/7f811e665211dcfd511e9c4431bbfff6e99e3596) | `bb06bf839d96bd4bf2ed9031c20895a876600a6add957cc3a41353b107dcfb45` |
| [`crypto_bls_fp_from_bytes`](reference/bls12-381.md#function-crypto_bls_fp_from_bytes) | [`6da9f76cd4`](https://github.com/bitminetech/asm-crypto/commit/6da9f76cd47c8d3b2204d87768ff735c9eb2a6b3) | `7482518f0fe23670860d5df5170be16f71d0df65548aa61daf937c9bd20a4562` |
| [`crypto_bls_fp_from_bytes64`](reference/hash-to-curve.md#function-crypto_bls_fp_from_bytes64) | [`ebb11481a2`](https://github.com/bitminetech/asm-crypto/commit/ebb11481a2f9165fa6b78eef5d83691efa43fd42) | `397019ede775a1faae8b8e195fdf4cc070949aaa7235f45baad5a5d07acf74b9` |
| [`crypto_bls_fp_inverse`](reference/bls12-381.md#function-crypto_bls_fp_inverse) | [`a4c69ae87b`](https://github.com/bitminetech/asm-crypto/commit/a4c69ae87bcbae827b39cd739463fe0d1726d408) | `b4a245c19ed03c9e2714a12830a4d5e3df8277886ffae70bf53b0301fc750301` |
| [`crypto_bls_fp_mul_standard`](reference/bls12-381.md#function-crypto_bls_fp_mul_standard) | [`8fa1aa6307`](https://github.com/bitminetech/asm-crypto/commit/8fa1aa6307e2899daa82469353a36299051c2ca4) | `bb7135d8e66ab2b4251771f8fe1bc859d79cbc197c2ef14dda76db9dbd6e51c1` |
| [`crypto_bls_fp_neg`](reference/bls12-381.md#function-crypto_bls_fp_neg) | [`ae56acd313`](https://github.com/bitminetech/asm-crypto/commit/ae56acd31369ec77ffbdc5f06b95df0be53e7f16) | `85b987d9d731f0d50a473507ebf89dcd762aeb0936a56cba8cb033aed80d052c` |
| [`crypto_bls_fp_pow`](reference/bls12-381.md#function-crypto_bls_fp_pow) | [`8fa1aa6307`](https://github.com/bitminetech/asm-crypto/commit/8fa1aa6307e2899daa82469353a36299051c2ca4) | `f7aa0ac35f3d6fe166451021491b1caaa584dfe1c8fdc53d43b5266addb091b3` |
| [`crypto_bls_fp_sign_bit`](reference/bls12-381.md#function-crypto_bls_fp_sign_bit) | [`c38cba5bad`](https://github.com/bitminetech/asm-crypto/commit/c38cba5bad87f6ddd4aa6b30909a61f2e68c0f13) | `883daaae2b7c44bbd44ac26f9b743db73dd9279993e7bd65b56e6c79d4e487ff` |
| [`crypto_bls_fp_sqrt`](reference/bls12-381.md#function-crypto_bls_fp_sqrt) | [`d7f810a1b5`](https://github.com/bitminetech/asm-crypto/commit/d7f810a1b532494194ef5ef1b1f3211a43b5791c) | `cd578e26831ed7995f9bd1a92185cf4d897c88bf907615375d4d70afba331950` |
| [`crypto_bls_fp_sub_standard`](reference/bls12-381.md#function-crypto_bls_fp_sub_standard) | [`aa84b2e8a1`](https://github.com/bitminetech/asm-crypto/commit/aa84b2e8a1beabccd6c0f382d5ffe761924abf91) | `76fcc37af94bc5dd27b5aff9d4020497e3d6bdabbe5e9cbb6336e797bf20db99` |
| [`crypto_bls_fp_to_bytes`](reference/bls12-381.md#function-crypto_bls_fp_to_bytes) | [`b3e7cc19d3`](https://github.com/bitminetech/asm-crypto/commit/b3e7cc19d31a2bcc85ae2e02311812bdd8788fbb) | `6b4c2e6af9f85f53a84f2be22570c2a4c733ae0d48318c2795c7eb4aacbd8733` |
| [`crypto_bls_g1_add`](reference/bls12-381.md#function-crypto_bls_g1_add) | [`f074a13dad`](https://github.com/bitminetech/asm-crypto/commit/f074a13dad670ff8df25f2d517e303b407b8153e) | `b3cb1360087f17bd6436fe4a019b8e1eb9bee60f8ec920c5dd3639e0ec4f1dc2` |
| [`crypto_bls_g1_add_select`](reference/bls12-381.md#function-crypto_bls_g1_add_select) | [`bfea077551`](https://github.com/bitminetech/asm-crypto/commit/bfea077551bd0310be65cdd8e28d35249190b0fc) | `5d491b828755d3c7543112fed9df4d6438b7d071a9a4ca481225aaf9d1e9a8c3` |
| [`crypto_bls_g1_affine`](reference/bls12-381.md#function-crypto_bls_g1_affine) | [`a9bc623bb5`](https://github.com/bitminetech/asm-crypto/commit/a9bc623bb5262aa739bece2c8d46dde129f90bbf) | `2dfab22139267fbc8a370b92c91149235b58f4494f534a0dd78976f05c2a9eaf` |
| [`crypto_bls_g1_compress`](reference/bls12-381.md#function-crypto_bls_g1_compress) | [`257b9978a8`](https://github.com/bitminetech/asm-crypto/commit/257b9978a882480c1aa87ef74ad07b5154bbce50) | `027db1d6a4b6bda44ecebb3f70bb77463987a5f2c1e3143096a6b4993bd38278` |
| [`crypto_bls_g1_decode`](reference/bls12-381.md#function-crypto_bls_g1_decode) | [`baef2143f4`](https://github.com/bitminetech/asm-crypto/commit/baef2143f46dffc6299fd78033cc547e528949d1) | `3feff5f3c28b7de5b4da4cc298782212cb736b976aeb102718c1c9c6ec239b48` |
| [`crypto_bls_g1_double`](reference/bls12-381.md#function-crypto_bls_g1_double) | [`424dcd4c11`](https://github.com/bitminetech/asm-crypto/commit/424dcd4c11ed37bca73e6bee7a6b08d148b83583) | `57ade2c566971ce485b080aa800b7cfb6474d8441c8885f829631eb7c33027ce` |
| [`crypto_bls_g1_in_subgroup`](reference/bls12-381.md#function-crypto_bls_g1_in_subgroup) | [`8c6304067d`](https://github.com/bitminetech/asm-crypto/commit/8c6304067d66f79b0b069aed727b1ac3cdaaa4c6) | `92a278c7846290abd10ced46cfc11db468b46889cabb9746e9bd479ed60a14ed` |
| [`crypto_bls_g1_mul`](reference/bls12-381.md#function-crypto_bls_g1_mul) | [`297fd3370c`](https://github.com/bitminetech/asm-crypto/commit/297fd3370cf8cee980a06ff1b528015196f3a54d) | `c63b31ac295147d2effeee81020d843869d427ef418cd4dd8d449ff01cf4f2d3` |
| [`crypto_bls_g1_neg`](reference/bls12-381.md#function-crypto_bls_g1_neg) | [`455173a559`](https://github.com/bitminetech/asm-crypto/commit/455173a55973c198a44babd51a7c4fbcc6923f5b) | `2ccb38c46e11ef569fbb65446ca42e374e3dfba65ad2c9edb125e9ab8ff13c7a` |
| [`crypto_bls_g1_uncompress`](reference/bls12-381.md#function-crypto_bls_g1_uncompress) | [`c29fbdd045`](https://github.com/bitminetech/asm-crypto/commit/c29fbdd0452f02ae0e4f82840eb9271dccc94b9b) | `0af1b03f2e1ef2a945f8809a5ebb07e3b9346ca78202ae249c2dade949bcd3e1` |
| [`crypto_bls_g2_affine`](reference/bls12-381.md#function-crypto_bls_g2_affine) | [`91f418ba18`](https://github.com/bitminetech/asm-crypto/commit/91f418ba18fef4ad0dfb076e5ab39f697202fdd9) | `860d03d09226d4d0952462bdcfce545704971ce1b725efc9f127a8576f0d961b` |
| [`crypto_bls_g2_compress`](reference/bls12-381.md#function-crypto_bls_g2_compress) | [`fc1794cd2e`](https://github.com/bitminetech/asm-crypto/commit/fc1794cd2e5f05492562bf854a13a3a635ced7c0) | `34f7fc21967677e7436e37939c96910f7206f45eb442f3560f16f9546eb46b9c` |
| [`crypto_bls_g2_neg`](reference/bls12-381.md#function-crypto_bls_g2_neg) | [`d3397a1740`](https://github.com/bitminetech/asm-crypto/commit/d3397a1740d170ff8661a91038edbd7eea9d573d) | `82ec29c1b491db50c652ebd3e1a56353b308c78709473eed4cc625005f5a0e3c` |
| [`crypto_bls_key_validate`](reference/bls-signatures.md#function-crypto_bls_key_validate) | [`2e3110e809`](https://github.com/bitminetech/asm-crypto/commit/2e3110e809e4b609e9cd0272e1b40f83c1f96670) | `32f7762f1ee0c3b356ecd049a3d44ab488f3b0119f316a9a96ac430823211aa5` |
| [`crypto_bls_key_validate_point`](reference/bls-signatures.md#function-crypto_bls_key_validate_point) | [`2e3110e809`](https://github.com/bitminetech/asm-crypto/commit/2e3110e809e4b609e9cd0272e1b40f83c1f96670) | `4da0b54adf8c572fa3f97ad4faab1b4e129e6bfc394076d941e28c48e1cdbe49` |
| [`crypto_bls_psi`](reference/hash-to-curve.md#function-crypto_bls_psi) | [`daaa7fa583`](https://github.com/bitminetech/asm-crypto/commit/daaa7fa58316050d2c8ce96831de6e91cd642b19) | `7e3a73f5a0abd8dc41ab76df3a21f2694e3adfeb1559d1b86d37e9e0701bd60f` |
| [`crypto_bls_psi2`](reference/hash-to-curve.md#function-crypto_bls_psi2) | [`46eb696d78`](https://github.com/bitminetech/asm-crypto/commit/46eb696d78132a475d120aa37381e44b6711168f) | `00a53de1d4a124c2e0cfc5adec5828d2d531b4d569903929bc17c01c9f2ab14a` |
| [`crypto_chacha20_aead_decrypt`](reference/chacha20-poly1305.md#function-crypto_chacha20_aead_decrypt) | [`bcdea2ae32`](https://github.com/bitminetech/asm-crypto/commit/bcdea2ae3220611673d807161ce2d691ebf031de) | `7058597c8c57707de9dd3368364d7bad7dc59ff3953e97e3f7ad981eecf5b6bc` |
| [`crypto_chacha20_aead_encrypt`](reference/chacha20-poly1305.md#function-crypto_chacha20_aead_encrypt) | [`1394f4c2f2`](https://github.com/bitminetech/asm-crypto/commit/1394f4c2f2be813453a1646289cb7f0b21f45135) | `80596c4bff9bb7028447b3c96520acf0d02240f6e48791bf5434d6290d69d3fe` |
| [`crypto_chacha20_block`](reference/chacha20.md#function-crypto_chacha20_block) | [`ea17cf035e`](https://github.com/bitminetech/asm-crypto/commit/ea17cf035e52c07e446a7c19d64d14b6c703b6a4) | `de2e7730cfea3cfe6bdb658498557ff6e5d68c059f611bb157b4fffac6321428` |
| [`crypto_chacha20_xor`](reference/chacha20.md#function-crypto_chacha20_xor) | [`9c1bb97216`](https://github.com/bitminetech/asm-crypto/commit/9c1bb97216b6e912ceed67977c554307b73c7bc9) | `8a8eb94fb7ba2259bc3d3b9198daa440a011c3c17351edb5875eef3c7f456716` |
| [`crypto_ed25519_expand`](reference/ed25519.md#function-crypto_ed25519_expand) | [`38fe7c5b66`](https://github.com/bitminetech/asm-crypto/commit/38fe7c5b664ad8d5a5423e432cfc9ae884ea60ab) | `545bc0ac9d82e14156df97acc9c050738933d9eef107afd5eb37a3eaf50322ab` |
| [`crypto_ed25519_fe_add`](reference/ed25519.md#function-crypto_ed25519_fe_add) | [`c8fe691525`](https://github.com/bitminetech/asm-crypto/commit/c8fe691525ebf39c4cfa4e0cc2d9d86f8897cbbb) | `36bb200503a719a9c6b9b247eda09a596385b4e9c54493de29f72007d7ac82bd` |
| [`crypto_ed25519_fe_freeze`](reference/ed25519.md#function-crypto_ed25519_fe_freeze) | [`53260c6852`](https://github.com/bitminetech/asm-crypto/commit/53260c685281f4dc1ac8ea44c96d0c01b27c329f) | `e51d2dc8bb0ac74f21880b417d64c0c561b2a1ba6b399d7e95a2d4a7d4fde6e7` |
| [`crypto_ed25519_fe_mul`](reference/ed25519.md#function-crypto_ed25519_fe_mul) | [`fd91f5c695`](https://github.com/bitminetech/asm-crypto/commit/fd91f5c695f2017b6b7bae2b0cd3160c57a0058a) | `bc1b85fb29744a66995a437b94c0466cd1e1c6fa3f7b440a0bfb649aefa5b92a` |
| [`crypto_ed25519_fe_pow`](reference/ed25519.md#function-crypto_ed25519_fe_pow) | [`7726385c30`](https://github.com/bitminetech/asm-crypto/commit/7726385c303f7038b29d80eaa8367a6656517cd6) | `788a70baadecab4861c455306b91f5bf334ad7fe4fb8c99d1993e9c1577fac27` |
| [`crypto_ed25519_fe_sub`](reference/ed25519.md#function-crypto_ed25519_fe_sub) | [`978fcef928`](https://github.com/bitminetech/asm-crypto/commit/978fcef928fbadde3103282f1787d6a6938b4ece) | `c5bc15fcd4d4ba3aa8111b21dfdab6a8b72a1eb2c189164bfafca714773b62b4` |
| [`crypto_ed25519_hash`](reference/ed25519.md#function-crypto_ed25519_hash) | [`3c2b490758`](https://github.com/bitminetech/asm-crypto/commit/3c2b4907581eaf61f34ecae2687bc228d1e11587) | `cdfa591b48703c4ad2643db54de31261eef327d64f99ee8ffa062518f3e16439` |
| [`crypto_ed25519_point_add`](reference/ed25519.md#function-crypto_ed25519_point_add) | [`360b73bed5`](https://github.com/bitminetech/asm-crypto/commit/360b73bed59e20af395fb1514d5e8e6c8a673663) | `35ba2f255893240c9feec0995f1e2810f204db95b711af5cab521e90aca3f8e9` |
| [`crypto_ed25519_point_decode`](reference/ed25519.md#function-crypto_ed25519_point_decode) | [`6fc8640438`](https://github.com/bitminetech/asm-crypto/commit/6fc8640438807e6d6c47e2472861e2eed5851485) | `a2c581cdda2cdf42ca2da1b0a6388ac0570f41c9294d0f4a08370c1f6c0ee991` |
| [`crypto_ed25519_point_double`](reference/ed25519.md#function-crypto_ed25519_point_double) | [`56c2d2acd7`](https://github.com/bitminetech/asm-crypto/commit/56c2d2acd733943fd101f089358a1c148b566910) | `4328992e730a7ce9ea614bf8caa9b5874418db87720c0ff185bf080638af1445` |
| [`crypto_ed25519_point_encode`](reference/ed25519.md#function-crypto_ed25519_point_encode) | [`7ddfe19dfb`](https://github.com/bitminetech/asm-crypto/commit/7ddfe19dfb81700384b044463a19c462903c7870) | `3f1d47c3d8ee37fc4141e44b80a6914fd94731bcc06d639767a1f901eb1331e8` |
| [`crypto_ed25519_point_mul`](reference/ed25519.md#function-crypto_ed25519_point_mul) | [`459f8f7936`](https://github.com/bitminetech/asm-crypto/commit/459f8f7936765a7ba3599dce90837fd683f5471c) | `9b64c6e0bc68160749a15bc82defdb07d142c573942c3d39be137e384141a016` |
| [`crypto_ed25519_public_key`](reference/ed25519.md#function-crypto_ed25519_public_key) | [`7bd984c8d4`](https://github.com/bitminetech/asm-crypto/commit/7bd984c8d4eb20a27f250d928d8b4a5175f883bd) | `b2c131dbff6e37f85fa68074908bae87386f850b6ae8d0db6736af14979a2e84` |
| [`crypto_ed25519_scalar_add`](reference/ed25519.md#function-crypto_ed25519_scalar_add) | [`c86918f129`](https://github.com/bitminetech/asm-crypto/commit/c86918f12915124c3cf0b5ad72b76e86d4554111) | `51f3b4a276f6ef19d0c2dbb86c0380294aa22547f8543cbb3c2b651677724762` |
| [`crypto_ed25519_scalar_mul`](reference/ed25519.md#function-crypto_ed25519_scalar_mul) | [`b9c583dd54`](https://github.com/bitminetech/asm-crypto/commit/b9c583dd5425f8531d3f2cb18826f81d8bed05f9) | `b3960f6cc2660607dcd7be873424589377035e41f296f13254722e6bc8978c7f` |
| [`crypto_ed25519_scalar_reduce`](reference/ed25519.md#function-crypto_ed25519_scalar_reduce) | [`d1733b469d`](https://github.com/bitminetech/asm-crypto/commit/d1733b469df9ff0551774238ac479cb477153519) | `ecad71bb7107226793c5750e55b006bd38ed83c27cf8fbccee0ce6a6e8c008bc` |
| [`crypto_ed25519_sign`](reference/ed25519.md#function-crypto_ed25519_sign) | [`c7b4e9daf7`](https://github.com/bitminetech/asm-crypto/commit/c7b4e9daf722f16819bd931dfca897500b034e63) | `20e556dff545f8438386fb09321dd0991ffe843eaf4f0512599547ab2808df00` |
| [`crypto_ed25519_verify`](reference/ed25519.md#function-crypto_ed25519_verify) | [`d1b7bb4031`](https://github.com/bitminetech/asm-crypto/commit/d1b7bb4031a78d874a35216b116462285b9517bd) | `02de18be60b76d146b4bad1e0504ad8088b1d94ff03dbee49d3b2851cc46f8ae` |
| [`crypto_hkdf_expand`](reference/hkdf.md#function-crypto_hkdf_expand) | [`a0fb1a1dee`](https://github.com/bitminetech/asm-crypto/commit/a0fb1a1deee8ea16ece2cd076d60d952dc63637a) | `4721206594c4c3b7d61461516772f55df44dd3e73369affa700e44887904abc9` |
| [`crypto_hkdf_extract`](reference/hkdf.md#function-crypto_hkdf_extract) | [`a0fb1a1dee`](https://github.com/bitminetech/asm-crypto/commit/a0fb1a1deee8ea16ece2cd076d60d952dc63637a) | `40260db391d89c59d1e712e1608441a3d4e23a4c8c80b1e613f98441df41eebf` |
| [`crypto_hmac_finish`](reference/hmac.md#function-crypto_hmac_finish) | [`a0fb1a1dee`](https://github.com/bitminetech/asm-crypto/commit/a0fb1a1deee8ea16ece2cd076d60d952dc63637a) | `22a504ee3d967a896cf5d2693dc070805398b5237cde846425539bd467dbc834` |
| [`crypto_hmac_key`](reference/hmac.md#function-crypto_hmac_key) | [`a0fb1a1dee`](https://github.com/bitminetech/asm-crypto/commit/a0fb1a1deee8ea16ece2cd076d60d952dc63637a) | `91b84433c4b1f9ec32d826aa97e2ff65f23713e21c58617b59ec54496f571077` |
| [`crypto_hmac_sha256`](reference/hmac.md#function-crypto_hmac_sha256) | [`a0fb1a1dee`](https://github.com/bitminetech/asm-crypto/commit/a0fb1a1deee8ea16ece2cd076d60d952dc63637a) | `a91ba838ef8deaf72d8764eb34ff5389b15e164894ed65de190fa830cd13624b` |
| [`crypto_keccak256`](reference/keccak-256.md#function-crypto_keccak256) | [`382c3674a4`](https://github.com/bitminetech/asm-crypto/commit/382c3674a4a3d12d33037b6045119a29f12316a1) | `ffa1653e90d5ef830e05dcb6438aa86a95b6905974898dc52a8a9cacebe2d4c5` |
| [`crypto_kzg_bit_reversal`](reference/kzg.md#function-crypto_kzg_bit_reversal) | [`f4ad517532`](https://github.com/bitminetech/asm-crypto/commit/f4ad5175327879a8c530563b82dea12e2a839479) | `47aaf768dcb8b02a8b6713e9dbd125f6cfa8ca62003a5346b8343f57d5abf9d0` |
| [`crypto_kzg_blob_to_poly`](reference/kzg.md#function-crypto_kzg_blob_to_poly) | [`60110ce88b`](https://github.com/bitminetech/asm-crypto/commit/60110ce88b69dd7de48f58d8a7a5850dbf83ee09) | `48caf5ba824b7687cbd08f3cbca9d1a59309e01865916090f58051d28800c724` |
| [`crypto_kzg_check_cell_indices`](reference/kzg-cells.md#function-crypto_kzg_check_cell_indices) | [`c8ada4b8df`](https://github.com/bitminetech/asm-crypto/commit/c8ada4b8df39ea65f0448c5430f3b0b199c3533a) | `195f4525c43c20e5be8f5be185b3fbc6e66d02c47494c794f14c5f96f4ace861` |
| [`crypto_kzg_domain`](reference/kzg.md#function-crypto_kzg_domain) | [`ddb703d380`](https://github.com/bitminetech/asm-crypto/commit/ddb703d380c583a747c2103c4e3a19b9cdbaa523) | `745475bbe95229599321643634678720e87d2d1c9e6577915448a3748fb469dd` |
| [`crypto_kzg_fr_add`](reference/kzg.md#function-crypto_kzg_fr_add) | [`817284e5ae`](https://github.com/bitminetech/asm-crypto/commit/817284e5aea08cc16ef57e3f76ead1a25f9ce51a) | `4f16c8214f74c8144e6b824a7abfd69b82fc50bfabd55017737077e8ca704964` |
| [`crypto_kzg_fr_canonical`](reference/kzg.md#function-crypto_kzg_fr_canonical) | [`fe3a0dd9aa`](https://github.com/bitminetech/asm-crypto/commit/fe3a0dd9aa446f0ca6a0473ad289b22d854429b4) | `37b53733645a5b46141c9b37e12cad2f2fc9b8ac6f43d5299db38fd75e13dbc1` |
| [`crypto_kzg_fr_from_bytes`](reference/kzg.md#function-crypto_kzg_fr_from_bytes) | [`09fbe5b518`](https://github.com/bitminetech/asm-crypto/commit/09fbe5b518754e5bac156374000f6e2143a15703) | `cc1aff988ed228e8c573ad820807f325e93f26daed2d7f7951e04e76e55fd380` |
| [`crypto_kzg_fr_from_digest`](reference/kzg.md#function-crypto_kzg_fr_from_digest) | [`6516747d74`](https://github.com/bitminetech/asm-crypto/commit/6516747d746bde572c0aa9d22f50d8eccec4e73a) | `936206ea4f9005145053d800f18751944c33708184af0ab6da74f5de6a718076` |
| [`crypto_kzg_fr_from_u64`](reference/kzg.md#function-crypto_kzg_fr_from_u64) | [`14a66a9356`](https://github.com/bitminetech/asm-crypto/commit/14a66a93568d5d0da9e85dc0e9814cfc4c8cf11d) | `c868b364b430af23dc7062e9ca685ef28f8fbf36803e7fc047a8a58c86fc1627` |
| [`crypto_kzg_fr_inverse`](reference/kzg.md#function-crypto_kzg_fr_inverse) | [`85c2d8220f`](https://github.com/bitminetech/asm-crypto/commit/85c2d8220fc5ff2ad58063323625ac2724fdbe13) | `8a74e2bea874abef15a6091e50e7965ea493426002e674d5047717f46b83ae95` |
| [`crypto_kzg_fr_mul`](reference/kzg.md#function-crypto_kzg_fr_mul) | [`876f9881ca`](https://github.com/bitminetech/asm-crypto/commit/876f9881ca0a8a0e68393553bb0914ca7eefde16) | `49ba755e89760fb65af937638af41f543ada98a31a64d48a842564100aa68ded` |
| [`crypto_kzg_fr_neg`](reference/kzg.md#function-crypto_kzg_fr_neg) | [`0d976346d1`](https://github.com/bitminetech/asm-crypto/commit/0d976346d185c4b20f9983c994671d25a1160f35) | `6c0423fe343f74c90fe09ffa8f02188635b1e8fb0f40fb162d4767cda5763433` |
| [`crypto_kzg_fr_pow`](reference/kzg.md#function-crypto_kzg_fr_pow) | [`4373a197e3`](https://github.com/bitminetech/asm-crypto/commit/4373a197e3d5eb7372b29bbbec21949b24de2ebd) | `4369e632299c547c0ca99ac4d432699258192b92fed26f587a4548602ac6bc81` |
| [`crypto_kzg_fr_sub`](reference/kzg.md#function-crypto_kzg_fr_sub) | [`d0cf2ed3dc`](https://github.com/bitminetech/asm-crypto/commit/d0cf2ed3dc40cd1155e0407c6ca8239d4092c4ed) | `128a0149e72357f32c40f50c5e8efe8d68961eab14208a7b96203d9aa2cf8b5f` |
| [`crypto_kzg_fr_to_bytes`](reference/kzg.md#function-crypto_kzg_fr_to_bytes) | [`3a11a38076`](https://github.com/bitminetech/asm-crypto/commit/3a11a38076e583cd4cae401bb7558816f472356e) | `381ac59cbf715503274c6c17e2445a609ee489358e6d8a363f60bde5a82a182e` |
| [`crypto_kzg_roots_of_unity`](reference/kzg.md#function-crypto_kzg_roots_of_unity) | [`41fccd3383`](https://github.com/bitminetech/asm-crypto/commit/41fccd33835a2d2027ea333b01da2fc4e513eb7c) | `87aa3fa5d6f46b367e7b2206b22fe1a86b425f9bb5a1f603feb1588237e423bd` |
| [`crypto_kzg_shift_vals`](reference/kzg-cells.md#function-crypto_kzg_shift_vals) | [`1499256595`](https://github.com/bitminetech/asm-crypto/commit/14992565957ae01aaad0d32a006894c623d09462) | `de35bd640c139bd756aa1430cef1a0f9fa2196919bc549b00cedd3e1063611c6` |
| [`crypto_kzg_validate_g1`](reference/kzg.md#function-crypto_kzg_validate_g1) | [`b4c29f28d0`](https://github.com/bitminetech/asm-crypto/commit/b4c29f28d0c3093d0753a97f7bf0375179951fc2) | `0cb59f586a1cc6c596a6ac34b0f93519a6736ea1f9e11f87631ed1e35750901d` |
| [`crypto_poly1305_blocks`](reference/poly1305.md#function-crypto_poly1305_blocks) | [`6ace325de3`](https://github.com/bitminetech/asm-crypto/commit/6ace325de32cf5b69a2ad0d06e235a614ff0132a) | `849d5e4f31eaa08a70522525e5808c788c3f2a13596b157eecf7d5017fd3c023` |
| [`crypto_poly1305_emit`](reference/poly1305.md#function-crypto_poly1305_emit) | [`344655af49`](https://github.com/bitminetech/asm-crypto/commit/344655af49f333bed9096961341a061da5b0c42c) | `8bfe9a521f79a75729c82a7cbd7364e7318a7882b0474623307f8423f0693155` |
| [`crypto_poly1305_init`](reference/poly1305.md#function-crypto_poly1305_init) | [`53dcdd62e3`](https://github.com/bitminetech/asm-crypto/commit/53dcdd62e3fb014036adc390c28e0977475e7281) | `2dfc6bfef37a7af9e73d2d0b6798332f14f2069145028b400d1d32ddc39784f2` |
| [`crypto_poly1305_mac`](reference/poly1305.md#function-crypto_poly1305_mac) | [`48d87ee247`](https://github.com/bitminetech/asm-crypto/commit/48d87ee24737ff9be63b0baa0d77f27c10df8306) | `a3b52648dfd471265213c51df4ca6323a6386420d27fdfdcefa22e7eff255f23` |
| [`crypto_sha256`](reference/sha-256.md#function-crypto_sha256) | [`5af22ad0e7`](https://github.com/bitminetech/asm-crypto/commit/5af22ad0e73fa2fde283e521e3049cf086741ffc) | `8a4170db30dd2cadd41bb44dbdf7938be55af8e6e5ed78d4b5d0bed76982ead2` |
| [`crypto_sha512`](reference/sha-512.md#function-crypto_sha512) | [`ec4b366e26`](https://github.com/bitminetech/asm-crypto/commit/ec4b366e269e9c9c9dc57d68df0715926269ccbb) | `bb5d2f606ae46c08064fa87a08562ae35aaf1ae171916502e6a7485cda9b32a9` |
| [`crypto_sha512_blocks`](reference/sha-512.md#function-crypto_sha512_blocks) | [`8f471e49ae`](https://github.com/bitminetech/asm-crypto/commit/8f471e49ae6702c864658c18d76b08ba74ec98e1) | `05b9165c0e61e3c523ca2945e8da8d2d497d1aca7ce27232171990c1e5ac34e3` |
| [`crypto_sha512_final`](reference/sha-512.md#function-crypto_sha512_final) | [`8b3ea18072`](https://github.com/bitminetech/asm-crypto/commit/8b3ea180723ad7d4984404dd227cef3531c70b9d) | `fdd97e234482cb0d0e78ec01e0157bca889d2cc46b264abc8a142aac30712ad3` |
| [`crypto_sha512_init`](reference/sha-512.md#function-crypto_sha512_init) | [`7f5b716c92`](https://github.com/bitminetech/asm-crypto/commit/7f5b716c92ab0e3807e3931f28cd148f63032acd) | `1ef470146e549f7d58a591d27f1af6928d176980b1f3cc274eedd6b7c37ae320` |
| [`crypto_sha512_update`](reference/sha-512.md#function-crypto_sha512_update) | [`9d6c074bae`](https://github.com/bitminetech/asm-crypto/commit/9d6c074baee8bb2427e1a61eb3efcf3b1a262cf6) | `8f39d73d9c7d4086bfa5146f77b4424c4b241ef5feafa44da3bb5139b7d4c0e8` |
| [`crypto_x25519`](reference/x25519.md#function-crypto_x25519) | [`cd0be339ed`](https://github.com/bitminetech/asm-crypto/commit/cd0be339ed15a34a5b8cf795306ecbf9afaf4725) | `47051b7a7955fc140ca76a66703b9a4d38a3337d1e80ba6b4e6a839be21e329a` |
| [`crypto_x25519_add`](reference/x25519.md#function-crypto_x25519_add) | [`67167fa310`](https://github.com/bitminetech/asm-crypto/commit/67167fa310566aad11be25be0ba20f347dfee68f) | `5ab86ade6c2081b6ff6c5abccd5fdc79e6c758c5c203ed8a5c2e1db9a7b96680` |
| [`crypto_x25519_cswap`](reference/x25519.md#function-crypto_x25519_cswap) | [`4b583df6c4`](https://github.com/bitminetech/asm-crypto/commit/4b583df6c4c61988b24247c5ed1a7ae10489f068) | `491632cddba415a7ee57cb371af47f4bd738c170efe261d97619f4d1d194495d` |
| [`crypto_x25519_invert`](reference/x25519.md#function-crypto_x25519_invert) | [`9b633eccd7`](https://github.com/bitminetech/asm-crypto/commit/9b633eccd75cfe7ed82cc07a559b8783e1e2e362) | `f03cc859eed7c331edd2e3f8e9fe7e4b96affa5f8bcf05f558bf441f5019dbbe` |
| [`crypto_x25519_mul`](reference/x25519.md#function-crypto_x25519_mul) | [`b618ba5983`](https://github.com/bitminetech/asm-crypto/commit/b618ba5983b6fc2d0e960f9f20350511c8554078) | `46d98dca7f93edc6dbe39de6085d60b368ccd4991026067d1c065830bece2a76` |
| [`crypto_x25519_mul_a24`](reference/x25519.md#function-crypto_x25519_mul_a24) | [`f542391971`](https://github.com/bitminetech/asm-crypto/commit/f5423919710809da9c07efc6b82949a2440fb44c) | `2d86ff6c2edf4f3a1aeef6d5934051d75e1a02e011b20cd3162b973b8d513281` |
| [`crypto_x25519_sub`](reference/x25519.md#function-crypto_x25519_sub) | [`b0f7da9d1f`](https://github.com/bitminetech/asm-crypto/commit/b0f7da9d1f5a672be9e6b309543043821be1844a) | `4b60b149244f053b946bd4468b5485c040af1a8643f21adc20580f586ab3da32` |

## Pending functions

- [`crypto_aes128_ctr`](reference/ctr.md#function-crypto_aes128_ctr)
- [`crypto_aes128_ctr_xor`](reference/ctr.md#function-crypto_aes128_ctr_xor)
- [`crypto_aes128_encrypt4`](reference/aes.md#function-crypto_aes128_encrypt4)
- [`crypto_aes128_gcm_ad`](reference/gcm.md#function-crypto_aes128_gcm_ad)
- [`crypto_aes128_gcm_ae`](reference/gcm.md#function-crypto_aes128_gcm_ae)
- [`crypto_aes128_ghash`](reference/gcm.md#function-crypto_aes128_ghash)
- [`crypto_bls_aggregate`](reference/bls-signatures.md#function-crypto_bls_aggregate)
- [`crypto_bls_aggregate_keys`](reference/bls-signatures.md#function-crypto_bls_aggregate_keys)
- [`crypto_bls_clear_cofactor`](reference/hash-to-curve.md#function-crypto_bls_clear_cofactor)
- [`crypto_bls_core_verify`](reference/bls-signatures.md#function-crypto_bls_core_verify)
- [`crypto_bls_core_verify_point`](reference/bls-signatures.md#function-crypto_bls_core_verify_point)
- [`crypto_bls_eth_aggregate_pubkeys`](reference/bls-signatures.md#function-crypto_bls_eth_aggregate_pubkeys)
- [`crypto_bls_eth_fast_aggregate_verify`](reference/bls-signatures.md#function-crypto_bls_eth_fast_aggregate_verify)
- [`crypto_bls_expand_message_xmd`](reference/hash-to-curve.md#function-crypto_bls_expand_message_xmd)
- [`crypto_bls_fast_aggregate_verify`](reference/bls-signatures.md#function-crypto_bls_fast_aggregate_verify)
- [`crypto_bls_fast_aggregate_verify_cached`](reference/bls-signatures.md#function-crypto_bls_fast_aggregate_verify_cached)
- [`crypto_bls_fast_verify`](reference/bls-signatures.md#function-crypto_bls_fast_verify)
- [`crypto_bls_final_exponentiation`](reference/bls12-381.md#function-crypto_bls_final_exponentiation)
- [`crypto_bls_fp12_cyclotomic_pow`](reference/bls12-381.md#function-crypto_bls_fp12_cyclotomic_pow)
- [`crypto_bls_fp12_cyclotomic_square`](reference/bls12-381.md#function-crypto_bls_fp12_cyclotomic_square)
- [`crypto_bls_fp12_frobenius`](reference/bls12-381.md#function-crypto_bls_fp12_frobenius)
- [`crypto_bls_fp12_inverse`](reference/bls12-381.md#function-crypto_bls_fp12_inverse)
- [`crypto_bls_fp12_mul`](reference/bls12-381.md#function-crypto_bls_fp12_mul)
- [`crypto_bls_fp12_mul_line`](reference/bls12-381.md#function-crypto_bls_fp12_mul_line)
- [`crypto_bls_fp12_square`](reference/bls12-381.md#function-crypto_bls_fp12_square)
- [`crypto_bls_fp2_sqrt`](reference/bls12-381.md#function-crypto_bls_fp2_sqrt)
- [`crypto_bls_fp6_inverse`](reference/bls12-381.md#function-crypto_bls_fp6_inverse)
- [`crypto_bls_fp6_mul`](reference/bls12-381.md#function-crypto_bls_fp6_mul)
- [`crypto_bls_g1_add_affine`](reference/bls12-381.md#function-crypto_bls_g1_add_affine)
- [`crypto_bls_g2_add`](reference/bls12-381.md#function-crypto_bls_g2_add)
- [`crypto_bls_g2_decode`](reference/bls12-381.md#function-crypto_bls_g2_decode)
- [`crypto_bls_g2_double`](reference/bls12-381.md#function-crypto_bls_g2_double)
- [`crypto_bls_g2_in_subgroup`](reference/bls12-381.md#function-crypto_bls_g2_in_subgroup)
- [`crypto_bls_g2_mul`](reference/bls12-381.md#function-crypto_bls_g2_mul)
- [`crypto_bls_g2_mul_neg_x`](reference/hash-to-curve.md#function-crypto_bls_g2_mul_neg_x)
- [`crypto_bls_g2_uncompress`](reference/bls12-381.md#function-crypto_bls_g2_uncompress)
- [`crypto_bls_hash_to_g2`](reference/hash-to-curve.md#function-crypto_bls_hash_to_g2)
- [`crypto_bls_hash_to_g2_point`](reference/hash-to-curve.md#function-crypto_bls_hash_to_g2_point)
- [`crypto_bls_iso_map_g2`](reference/hash-to-curve.md#function-crypto_bls_iso_map_g2)
- [`crypto_bls_key_cache_fill`](reference/bls-signatures.md#function-crypto_bls_key_cache_fill)
- [`crypto_bls_miller_add`](reference/bls12-381.md#function-crypto_bls_miller_add)
- [`crypto_bls_miller_double`](reference/bls12-381.md#function-crypto_bls_miller_double)
- [`crypto_bls_miller_loop`](reference/bls12-381.md#function-crypto_bls_miller_loop)
- [`crypto_bls_pairing_check`](reference/bls12-381.md#function-crypto_bls_pairing_check)
- [`crypto_bls_secret_key`](reference/bls-signatures.md#function-crypto_bls_secret_key)
- [`crypto_bls_sign`](reference/bls-signatures.md#function-crypto_bls_sign)
- [`crypto_bls_simple_swu`](reference/hash-to-curve.md#function-crypto_bls_simple_swu)
- [`crypto_bls_sk_to_pk`](reference/bls-signatures.md#function-crypto_bls_sk_to_pk)
- [`crypto_bls_swu_g`](reference/hash-to-curve.md#function-crypto_bls_swu_g)
- [`crypto_bls_verify`](reference/bls-signatures.md#function-crypto_bls_verify)
- [`crypto_bls_xmd`](reference/hash-to-curve.md#function-crypto_bls_xmd)
- [`crypto_kzg_batch_inverse`](reference/kzg.md#function-crypto_kzg_batch_inverse)
- [`crypto_kzg_blob_to_kzg_commitment`](reference/kzg.md#function-crypto_kzg_blob_to_kzg_commitment)
- [`crypto_kzg_cell_challenge`](reference/kzg-cells.md#function-crypto_kzg_cell_challenge)
- [`crypto_kzg_challenge`](reference/kzg.md#function-crypto_kzg_challenge)
- [`crypto_kzg_compute_blob_kzg_proof`](reference/kzg.md#function-crypto_kzg_compute_blob_kzg_proof)
- [`crypto_kzg_compute_cells`](reference/kzg-cells.md#function-crypto_kzg_compute_cells)
- [`crypto_kzg_compute_cells_and_kzg_proofs`](reference/kzg-cells.md#function-crypto_kzg_compute_cells_and_kzg_proofs)
- [`crypto_kzg_compute_challenge`](reference/kzg.md#function-crypto_kzg_compute_challenge)
- [`crypto_kzg_compute_kzg_proof`](reference/kzg.md#function-crypto_kzg_compute_kzg_proof)
- [`crypto_kzg_compute_verify_cell_kzg_proof_batch_challenge`](reference/kzg-cells.md#function-crypto_kzg_compute_verify_cell_kzg_proof_batch_challenge)
- [`crypto_kzg_coset_fft`](reference/kzg-cells.md#function-crypto_kzg_coset_fft)
- [`crypto_kzg_eval_to_coeff`](reference/kzg-cells.md#function-crypto_kzg_eval_to_coeff)
- [`crypto_kzg_evaluate`](reference/kzg.md#function-crypto_kzg_evaluate)
- [`crypto_kzg_extended_cells`](reference/kzg-cells.md#function-crypto_kzg_extended_cells)
- [`crypto_kzg_fft`](reference/kzg-cells.md#function-crypto_kzg_fft)
- [`crypto_kzg_fk20`](reference/kzg-cells.md#function-crypto_kzg_fk20)
- [`crypto_kzg_g1_fft`](reference/kzg-cells.md#function-crypto_kzg_g1_fft)
- [`crypto_kzg_g1_lincomb`](reference/kzg.md#function-crypto_kzg_g1_lincomb)
- [`crypto_kzg_interpolate`](reference/kzg-cells.md#function-crypto_kzg_interpolate)
- [`crypto_kzg_proof_impl`](reference/kzg.md#function-crypto_kzg_proof_impl)
- [`crypto_kzg_quotient_in_domain`](reference/kzg.md#function-crypto_kzg_quotient_in_domain)
- [`crypto_kzg_recover_cells_and_kzg_proofs`](reference/kzg-cells.md#function-crypto_kzg_recover_cells_and_kzg_proofs)
- [`crypto_kzg_trusted_setup_of_bytes`](reference/kzg.md#function-crypto_kzg_trusted_setup_of_bytes)
- [`crypto_kzg_verify_blob_kzg_proof`](reference/kzg.md#function-crypto_kzg_verify_blob_kzg_proof)
- [`crypto_kzg_verify_blob_kzg_proof_batch`](reference/kzg.md#function-crypto_kzg_verify_blob_kzg_proof_batch)
- [`crypto_kzg_verify_cell_kzg_proof_batch`](reference/kzg-cells.md#function-crypto_kzg_verify_cell_kzg_proof_batch)
- [`crypto_kzg_verify_impl`](reference/kzg.md#function-crypto_kzg_verify_impl)
- [`crypto_kzg_verify_kzg_proof`](reference/kzg.md#function-crypto_kzg_verify_kzg_proof)
- [`crypto_p256_ecdh`](reference/p256.md#function-crypto_p256_ecdh)
- [`crypto_p256_mod_add`](reference/p256.md#function-crypto_p256_mod_add)
- [`crypto_p256_mod_mul`](reference/p256.md#function-crypto_p256_mod_mul)
- [`crypto_p256_mod_pow`](reference/p256.md#function-crypto_p256_mod_pow)
- [`crypto_p256_mod_sub`](reference/p256.md#function-crypto_p256_mod_sub)
- [`crypto_p256_point_add`](reference/p256.md#function-crypto_p256_point_add)
- [`crypto_p256_point_affine`](reference/p256.md#function-crypto_p256_point_affine)
- [`crypto_p256_point_double`](reference/p256.md#function-crypto_p256_point_double)
- [`crypto_p256_point_load`](reference/p256.md#function-crypto_p256_point_load)
- [`crypto_p256_point_mul`](reference/p256.md#function-crypto_p256_point_mul)
- [`crypto_p256_public_key`](reference/p256.md#function-crypto_p256_public_key)
- [`crypto_p256_sign`](reference/p256.md#function-crypto_p256_sign)
- [`crypto_p256_verify`](reference/p256.md#function-crypto_p256_verify)
- [`crypto_secp256k1_decompress`](reference/secp256k1.md#function-crypto_secp256k1_decompress)
- [`crypto_secp256k1_ecdh`](reference/secp256k1.md#function-crypto_secp256k1_ecdh)
- [`crypto_secp256k1_lift_x`](reference/secp256k1.md#function-crypto_secp256k1_lift_x)
- [`crypto_secp256k1_mod_add`](reference/secp256k1.md#function-crypto_secp256k1_mod_add)
- [`crypto_secp256k1_mod_mul`](reference/secp256k1.md#function-crypto_secp256k1_mod_mul)
- [`crypto_secp256k1_mod_pow`](reference/secp256k1.md#function-crypto_secp256k1_mod_pow)
- [`crypto_secp256k1_mod_sub`](reference/secp256k1.md#function-crypto_secp256k1_mod_sub)
- [`crypto_secp256k1_point_add`](reference/secp256k1.md#function-crypto_secp256k1_point_add)
- [`crypto_secp256k1_point_affine`](reference/secp256k1.md#function-crypto_secp256k1_point_affine)
- [`crypto_secp256k1_point_double`](reference/secp256k1.md#function-crypto_secp256k1_point_double)
- [`crypto_secp256k1_point_mul`](reference/secp256k1.md#function-crypto_secp256k1_point_mul)
- [`crypto_secp256k1_public_key`](reference/secp256k1.md#function-crypto_secp256k1_public_key)
- [`crypto_secp256k1_sign`](reference/secp256k1.md#function-crypto_secp256k1_sign)
- [`crypto_secp256k1_verify`](reference/secp256k1.md#function-crypto_secp256k1_verify)

## Compatibility entry points

Seven transitional entry points are tracked separately from the 217 functions. They still require migration or verification before a whole-library claim.

- [`crypto_bls_fp2_add_compat`](reference/bls12-381.md#function-crypto_bls_fp2_add_compat)
- [`crypto_bls_fp2_mul_nr_compat`](reference/bls12-381.md#function-crypto_bls_fp2_mul_nr_compat)
- [`crypto_bls_fp2_neg_legacy`](reference/bls12-381.md#function-crypto_bls_fp2_neg_legacy)
- [`crypto_bls_fp2_sub_compat`](reference/bls12-381.md#function-crypto_bls_fp2_sub_compat)
- [`crypto_bls_fp_add`](reference/bls12-381.md#function-crypto_bls_fp_add)
- [`crypto_bls_fp_mul`](reference/bls12-381.md#function-crypto_bls_fp_mul)
- [`crypto_bls_fp_sub`](reference/bls12-381.md#function-crypto_bls_fp_sub)
