/* crypto_bls_fp2_mul(a, b, result) uses the Fp2Element contract in docs/reference/bls12-381.md. */
/*
 * asm-crypto BLS12-381 definitions, in assembler syntax.
 * The requirement entries are in docs/reference/bls-signatures.md,
 * docs/reference/bls12-381.md and docs/reference/hash-to-curve.md.
 * Shared status codes: CRYPTO_INVALID_PRIVATE_KEY, CRYPTO_INVALID_PUBLIC_KEY,
 * CRYPTO_INVALID_SIGNATURE, CRYPTO_EMPTY_LIST and CRYPTO_INVALID_ENCODING,
 * in crypto.inc.
 */

/* Local Miller step contracts and stack bounds in docs/reference/bls12-381.md
 * crypto_bls_miller_double(t, p, line) and crypto_bls_miller_add(t, q, p, line)
 * update t, write the 288-byte line and return CRYPTO_OK. */

/* Status codes (ARCHITECTURE.md section 6). */
.set CRYPTO_BLS_XMD_LENGTH, 11          /* crypto_bls_expand_message_xmd: length is above 8160 (RFC 9380 section 5.3.1) */
.set CRYPTO_BLS_POINT_AT_INFINITY, 12   /* crypto_bls_hash_to_g2: the point has no affine form */

/* Size word plus five 576-byte Fp12 elements. */
.set CRYPTO_BLS_FE_SIZE, 2888

/* Encodings. */
.set CRYPTO_BLS_SECRET_KEY_SIZE, 32     /* big-endian, 1 to r - 1 */
.set CRYPTO_BLS_PUBLIC_KEY_SIZE, 48     /* compressed G1 point */
.set CRYPTO_BLS_SIGNATURE_SIZE, 96      /* compressed G2 point */
.set CRYPTO_BLS_G2_AFFINE_SIZE, 192     /* G2Xy: four 48-byte little-endian Montgomery coefficients */
.set CRYPTO_BLS_XMD_MAX_LENGTH, 8160    /* 255 * 32, RFC 9380 section 5.3.1 */

/*
 * Lists of keys and of signatures: a standalone list (ARCHITECTURE.md
 * section 6): size at 0, offset at 8, count at 16, where count is the number
 * of entries; the entries follow each other from offset, 48 or 96 bytes each.
 */
.set CRYPTO_BLS_LIST_SIZE, 0
.set CRYPTO_BLS_LIST_OFFSET, 8
.set CRYPTO_BLS_LIST_COUNT, 16
.set CRYPTO_BLS_LIST_FIXED, 24

/*
 * A key cache (BlsKeyCache): size at 0, key_stride at 8, then the entries
 * as a list: offset at 16, count at 24. Each entry (BlsKeyEntry) is status
 * (0 empty, 1 valid, 2 invalid), the 48 key bytes, then the affine point:
 * x and y in Montgomery form.
 */
.set CRYPTO_BLS_CACHE_KEY_STRIDE, 8
.set CRYPTO_BLS_CACHE_OFFSET, 16
.set CRYPTO_BLS_CACHE_COUNT, 24
.set CRYPTO_BLS_CACHE_FIXED, 32
.set CRYPTO_BLS_ENTRY_STATUS, 0
.set CRYPTO_BLS_ENTRY_KEY, 8
.set CRYPTO_BLS_ENTRY_POINT, 56
.set CRYPTO_BLS_ENTRY_BYTES, 152

/*
 * Scratch sizes: the size field of a scratch buffer is at least this many
 * bytes plus the count of the message (and of the DST where named).
 */
.set CRYPTO_BLS_SCRATCH, 8192           /* sign, verify, the fast aggregate checks: + message */
.set CRYPTO_BLS_H2C_SCRATCH, 4096       /* expand_message_xmd, hash_to_g2: + message + DST */

/*
 * Internal layouts. An element of Fp is 6 little-endian 64-bit limbs, least
 * significant first, in Montgomery form a * 2^384 mod p (48 bytes). Fp2 is
 * c0, c1 (96 bytes); Fp6 is c0, c1, c2 over Fp2 (288 bytes); Fp12 is c0, c1
 * over Fp6 (576 bytes). A G1 point is x, y, z of Jacobian coordinates over
 * Fp (144 bytes); a G2 point is x, y, z over Fp2 (288 bytes). z = 0 is the
 * point at infinity.
 */
.set BLS_FP, 48
.set BLS_FP2, 96
.set BLS_FP6, 288
.set BLS_FP12, 576
.set BLS_G1, 144
.set BLS_G2, 288

/* The p record: p at 0, -p^-1 mod 2^64 at 48, 2^384 mod p at 56, 2^768 mod p at 104. */
.set BLS_FP_RECORD_INVERSE, 48
.set BLS_FP_RECORD_ONE, 56
.set BLS_FP_RECORD_R2, 104

/*
 * Functions, roles and allowed calls (ARCHITECTURE.md sections 4 and 5).
 * L0 helpers are listed in their documents as they are added.
 *
 * Internal Fp6 subtraction, Fp6 negation and Fp12 conjugation helper requirements:
 * docs/reference/bls12-381.md#function-crypto_bls_fp6_sub
 * docs/reference/bls12-381.md#function-crypto_bls_fp2_square
 * docs/reference/bls12-381.md#function-crypto_bls_fp6_mul_v
 * docs/reference/bls12-381.md#function-crypto_bls_fp6_neg
 * docs/reference/bls12-381.md#function-crypto_bls_fp12_conjugate
 *
 * | Function                             | Role | Arguments                                              | Requirements                       |
 * |--------------------------------------|------|--------------------------------------------------------|------------------------------------|
 * | crypto_bls_sk_to_pk                  | L2   | secret_key, public_key                                 | docs/reference/bls-signatures.md   |
 * | crypto_bls_sign                      | L2   | secret_key, message, scratch, signature                | docs/reference/bls-signatures.md   |
 * | crypto_bls_secret_key                | L0   | secret_key, scalar                                     | docs/reference/bls-signatures.md#function-crypto_bls_secret_key |
 * | crypto_bls_verify                    | L2   | public_key, message, signature, scratch, valid         | docs/reference/bls-signatures.md   |
 * | crypto_bls_aggregate                 | L2   | signatures, signature                                  | docs/reference/bls-signatures.md   |
 * | crypto_bls_fast_aggregate_verify     | L2   | public_keys, message, signature, scratch, valid        | docs/reference/bls-signatures.md   |
 * | crypto_bls_key_validate              | L2   | public_key, valid                                      | docs/reference/bls-signatures.md   |
 * | crypto_bls_eth_aggregate_pubkeys     | L2   | public_keys, public_key                                | docs/reference/bls-signatures.md   |
 * | crypto_bls_eth_fast_aggregate_verify | L2   | public_keys, message, signature, scratch, valid        | docs/reference/bls-signatures.md   |
 * | crypto_bls_g1_decode                 | L2   | bytes, point                                           | docs/reference/bls12-381.md        |
 * | crypto_bls_g1_compress               | L2   | point, bytes                                           | docs/reference/bls12-381.md        |
 * | crypto_bls_g1_add                    | L2   | first, second, point                                   | docs/reference/bls12-381.md        |
 * | crypto_bls_g1_add_select             | L0   | first, second, work                                    | docs/reference/bls12-381.md#function-crypto_bls_g1_add_select |
 * | crypto_bls_g1_affine                 | L0   | point, xy                                              | docs/reference/bls12-381.md#function-crypto_bls_g1_affine |
 * | crypto_bls_g1_add_affine             | L0   | point, xy, result                                      | docs/reference/bls12-381.md#function-crypto_bls_g1_add_affine |
 * | crypto_bls_g1_neg                    | L2   | point, negated                                         | docs/reference/bls12-381.md        |
 * | crypto_bls_g2_add                    | L0   | first, second, result                                  | docs/reference/bls12-381.md#function-crypto_bls_g2_add |
 * | crypto_bls_g2_affine                 | L0   | point, xy                                              | docs/reference/bls12-381.md#function-crypto_bls_g2_affine |
 * | crypto_bls_g2_decode                 | L2   | bytes, point                                           | docs/reference/bls12-381.md        |
 * | crypto_bls_g2_compress               | L2   | point, bytes                                           | docs/reference/bls12-381.md        |
 * | crypto_bls_swu_g                    | L0   | x, result                                              | docs/reference/hash-to-curve.md#function-crypto_bls_swu_g |
 * | crypto_bls_xmd                       | L0   | message, dst, length, work, uniform                    | docs/reference/hash-to-curve.md#function-crypto_bls_xmd |
 * | crypto_bls_expand_message_xmd        | L2   | message, dst, length, scratch, uniform                 | docs/reference/hash-to-curve.md    |
 * | crypto_bls_fp2_sqrt                 | L0   | a, result                                              | docs/reference/bls12-381.md#function-crypto_bls_fp2_sqrt |
 * | crypto_bls_final_exponentiation      | L0   | f, work, result                                        | docs/reference/bls12-381.md#function-crypto_bls_final_exponentiation |
 * | crypto_bls_fp12_inverse              | L0   | a, result                                              | docs/reference/bls12-381.md#function-crypto_bls_fp12_inverse |
 * | crypto_bls_hash_to_g2                | L2   | message, dst, scratch, point                           | docs/reference/hash-to-curve.md    |
 */
