/*
 * secp256k1 for ARM64 (AAPCS64): public keys, point decompression, ECDH,
 * and ECDSA signing (RFC 6979 nonces, low s) and verification.
 * Requirements: docs/reference/secp256k1.md. Layouts: include/secp256k1.inc.
 *
 * Numbers are 4 limbs of 64 bits, least significant first. Products use
 * Montgomery multiplication (CIOS) for both p and n. Points use projective
 * coordinates and the complete formulas of Renes, Costello and Batina
 * (algorithms 7 and 9, a = 0), so no point needs a special case. The scalar
 * multiplication doubles and adds for all 256 bits and picks the sum with a
 * mask. Signing discloses key validity and the final status.
 * x18 is never used. Every function that calls keeps an x29 frame record.
 */
.set ISA_ARM64, 1
.include "crypto.inc"
.include "secp256k1.inc"
.include "platform.inc"

/*
 * Frame of a non-leaf function: x29, x30, x19-x28 at sp + extra, then
 * locals at sp + 96. extra bytes of locals sit below at sp.
 */
/* The compact frame saves x19 through x22 and the frame and link registers. */
.macro ENTER locals, extra=0, compact=0
    stp     x29, x30, [sp, #-(96 - 48 * \compact + \locals)]!
    UNWIND_SAVE_FPLR_X (96 - 48 * \compact + \locals)
    mov     x29, sp
    UNWIND_SET_FP
    stp     x19, x20, [sp, #16]
    UNWIND_SAVE_REGP x19, x20, 16, (96 - 48 * \compact + \locals)
    stp     x21, x22, [sp, #32]
    UNWIND_SAVE_REGP x21, x22, 32, (96 - 48 * \compact + \locals)
    .if !\compact
    stp     x23, x24, [sp, #48]
    UNWIND_SAVE_REGP x23, x24, 48, (96 - 48 * \compact + \locals)
    stp     x25, x26, [sp, #64]
    UNWIND_SAVE_REGP x25, x26, 64, (96 - 48 * \compact + \locals)
    stp     x27, x28, [sp, #80]
    UNWIND_SAVE_REGP x27, x28, 80, (96 - 48 * \compact + \locals)
    .endif
    .if \extra
    sub     sp, sp, #\extra
    UNWIND_ALLOC \extra
    .endif
    UNWIND_END_PROLOGUE
.endm

.macro LEAVE locals, extra=0, compact=0
    UNWIND_BEGIN_EPILOGUE
    .if \extra
    add     sp, sp, #\extra
    UNWIND_FREE \extra
    .endif
    .if !\compact
    ldp     x27, x28, [sp, #80]
    UNWIND_RESTORE_REGP x27, x28, 80
    ldp     x25, x26, [sp, #64]
    UNWIND_RESTORE_REGP x25, x26, 64
    ldp     x23, x24, [sp, #48]
    UNWIND_RESTORE_REGP x23, x24, 48
    .endif
    ldp     x21, x22, [sp, #32]
    UNWIND_RESTORE_REGP x21, x22, 32
    ldp     x19, x20, [sp, #16]
    UNWIND_RESTORE_REGP x19, x20, 16
    ldp     x29, x30, [sp], #(96 - 48 * \compact + \locals)
    UNWIND_RESTORE_FPLR_X (96 - 48 * \compact + \locals)
    UNWIND_END_EPILOGUE
    ret
.endm

/* ---------------------------------------------------------------- Macros */

/* fn(sp + d, sp + a, sp + b, modulus record m). */
.macro OP fn, d, a, b, m
    add     x0, sp, #\a
    add     x1, sp, #\b
    mov     x2, \m
    add     x3, sp, #\d
    bl      \fn
.endm

.macro FMUL d, a, b, m=x28
    OP      crypto_secp256k1_mod_mul, \d, \a, \b, \m
.endm

/* Use dead input slots for intermediate results so both operands stay read-only. */
.macro FADD d, a, b, m=x28
    add     x0, sp, #\a
    add     x1, sp, #\b
    mov     x2, \m
    add     x3, sp, #\d
    bl      crypto_secp256k1_mod_add
.endm

.macro FSUB d, a, b, m=x28
    add     x0, sp, #\a
    add     x1, sp, #\b
    mov     x2, \m
    add     x3, sp, #\d
    bl      crypto_secp256k1_mod_sub
.endm

/* sp + d = b3 * (sp + a) mod p, with b3 = 21 in Montgomery form at x27. */
.macro FMULB3 d, a
    mov     x0, x27
    add     x1, sp, #\a
    mov     x2, x28
    add     x3, sp, #\d
    bl      crypto_secp256k1_mod_mul
.endm

/* Copy 32 bytes from src + soff to dst + doff. Uses x9 to x14. */
.macro COPY dst, doff, src, soff
    add     x13, \src, #\soff
    add     x14, \dst, #\doff
    ldp     x9, x10, [x13]
    ldp     x11, x12, [x13, #16]
    stp     x9, x10, [x14]
    stp     x11, x12, [x14, #16]
.endm

/* x9 to x12 = the 32 big-endian bytes at src, as limbs. */
.macro LOAD_BE src
    ldp     x12, x11, [\src]
    ldp     x10, x9, [\src, #16]
    rev     x9, x9
    rev     x10, x10
    rev     x11, x11
    rev     x12, x12
.endm

/* The limbs x9 to x12 as 32 big-endian bytes at dst. Uses x13, x14. */
.macro STORE_BE dst
    rev     x13, x12
    rev     x14, x11
    stp     x13, x14, [\dst]
    rev     x13, x10
    rev     x14, x9
    stp     x13, x14, [\dst, #16]
.endm

.macro LOAD_LIMBS src
    ldp     x9, x10, [\src]
    ldp     x11, x12, [\src, #16]
.endm

.macro STORE_LIMBS dst
    stp     x9, x10, [\dst]
    stp     x11, x12, [\dst, #16]
.endm

/* Flags: lo when the limbs x9 to x12 are below the 4 limbs at m. Uses x13 to x16. */
.macro BELOW m
    ldp     x13, x14, [\m]
    ldp     x15, x16, [\m, #16]
    cmp     x9, x13
    sbcs    xzr, x10, x14
    sbcs    xzr, x11, x15
    sbcs    xzr, x12, x16
.endm

/* Branch to label when the limbs x9 to x12 are all zero. Uses x13, x14. */
.macro IF_ZERO label
    orr     x13, x9, x10
    orr     x14, x11, x12
    orr     x13, x13, x14
    cbz     x13, \label
.endm

/* The limbs x9 to x12 minus n when they are n or more (they are below 2n). n record at m. Uses x13 to x16. */
.macro REDUCE_N m
    ldp     x13, x14, [\m]
    ldp     x15, x16, [\m, #16]
    subs    x13, x9, x13
    sbcs    x14, x10, x14
    sbcs    x15, x11, x15
    sbcs    x16, x12, x16
    csel    x9, x13, x9, hs
    csel    x10, x14, x10, hs
    csel    x11, x15, x11, hs
    csel    x12, x16, x12, hs
.endm

/* The point G at sp + off: x, y and Z = 1, in Montgomery form. Uses x9 to x14, x17. */
.macro LOAD_G off
    adr     x17, 322f
    COPY    sp, \off, x17, 0
    COPY    sp, (\off + 32), x17, 32
    adr     x17, 320f
    COPY    sp, (\off + 64), x17, CRYPTO_SECP256K1_MOD_ONE
.endm

/* The 32 bytes at sp + off = the number 1, or 0. */
.macro SET_ONE off
    add     x13, sp, #\off
    mov     x9, #1
    stp     x9, xzr, [x13]
    stp     xzr, xzr, [x13, #16]
.endm

.macro SET_ZERO off
    add     x13, sp, #\off
    stp     xzr, xzr, [x13]
    stp     xzr, xzr, [x13, #16]
.endm

/* ---------------------------------------------------------------- Public keys and ECDH */

.set K_D, 0
.set K_G, 32
.set K_Q, 128
.set K_XY, 224
.set K_FRAME, 288

/*
 * crypto_secp256k1_public_key(private_key, public_key) -> status
 * x19 private_key, x20 public_key.
 */
FUNCTION crypto_secp256k1_public_key
    ENTER   0, K_FRAME
    mov     x19, x0
    mov     x20, x1
    LOAD_BE x19
    mov     x0, #CRYPTO_INVALID_PRIVATE_KEY
    /* Reject zero and out-of-range keys at the same branch. */
    orr     x6, x9, x10
    orr     x7, x11, x12
    orr     x6, x6, x7
    adr     x17, 321f
    BELOW   x17
    csel    x6, x6, xzr, lo
    cbz     x6, 9f
    add     x15, sp, #K_D
    STORE_LIMBS x15
    LOAD_G  K_G
    add     x2, sp, #K_Q
    add     x1, sp, #K_D
    add     x0, sp, #K_G
    bl      crypto_secp256k1_point_mul
    add     x0, sp, #K_Q
    add     x1, sp, #K_XY
    bl      crypto_secp256k1_point_affine
    ldr     x9, [sp, #K_XY + 32]
    and     x9, x9, #1
    orr     x9, x9, #2
    strb    w9, [x20]
    add     x15, sp, #K_XY
    LOAD_LIMBS x15
    add     x15, x20, #1
    STORE_BE x15
    mov     x0, #CRYPTO_OK
9:  LEAVE   0, K_FRAME
END_FUNCTION crypto_secp256k1_public_key

/*
 * crypto_secp256k1_decompress(public_key, point) -> status
 * x19 public_key, x20 point. The point at sp, x and y at sp + 96.
 */
FUNCTION crypto_secp256k1_decompress
    ENTER   0, 160
    mov     x19, x0
    mov     x20, x1
    mov     x1, sp
    mov     x0, x19
    bl      crypto_secp256k1_lift_x
    cbnz    x0, 9f
    mov     x0, sp
    add     x1, sp, #96
    bl      crypto_secp256k1_point_affine
    add     x15, sp, #96
    LOAD_LIMBS x15
    STORE_BE x20
    add     x15, sp, #128
    LOAD_LIMBS x15
    add     x15, x20, #32
    STORE_BE x15
    mov     x0, #CRYPTO_OK
9:  LEAVE   0, 160
END_FUNCTION crypto_secp256k1_decompress

.set E_P, 32
.set E_S, 128
.set E_D, 0
.set E_XY, 224
.set E_FRAME, 288

/*
 * crypto_secp256k1_ecdh(public_key, private_key, shared) -> status
 * x21 public_key, x19 private_key, x20 shared.
 */
FUNCTION crypto_secp256k1_ecdh
    ENTER   0, E_FRAME
    mov     x21, x0
    mov     x19, x1
    mov     x20, x2
    add     x1, sp, #E_P
    mov     x0, x21
    bl      crypto_secp256k1_lift_x
    cbnz    x0, 9f
    LOAD_BE x19
    mov     x0, #CRYPTO_INVALID_PRIVATE_KEY
    /* Reject zero and out-of-range keys at the same branch. */
    orr     x6, x9, x10
    orr     x7, x11, x12
    orr     x6, x6, x7
    adr     x17, 321f
    BELOW   x17
    csel    x6, x6, xzr, lo
    cbz     x6, 9f
    add     x15, sp, #E_D
    STORE_LIMBS x15
    add     x2, sp, #E_S
    add     x1, sp, #E_D
    add     x0, sp, #E_P
    bl      crypto_secp256k1_point_mul
    add     x0, sp, #E_S
    add     x1, sp, #E_XY
    bl      crypto_secp256k1_point_affine
    ldr     x9, [sp, #E_XY + 32]
    and     x9, x9, #1
    orr     x9, x9, #2
    strb    w9, [x20]
    add     x15, sp, #E_XY
    LOAD_LIMBS x15
    add     x15, x20, #1
    STORE_BE x15
    mov     x0, #CRYPTO_OK
9:  LEAVE   0, E_FRAME
END_FUNCTION crypto_secp256k1_ecdh

/* ---------------------------------------------------------------- ECDSA */

.set S_KL, 0            /* K as a ByteList: 24 bytes of header, then K */
.set S_ML, 64           /* the HMAC message as a ByteList: V, a byte, x, h */
.set S_SCR, 192         /* HMAC scratch, 200 bytes */
.set S_OUT, 392         /* HMAC output */
.set S_D, 424           /* the private key d */
.set S_Z, 456           /* the hash, mod n */
.set S_K, 488           /* the nonce k */
.set S_G, 520
.set S_R, 616           /* k * G */
.set S_XY, 712
.set S_RR, 776          /* r */
.set S_S, 808           /* s */
.set S_T1, 840
.set S_T2, 872
.set S_T3, 904
.set S_ONE, 936
.set S_R2, 968          /* 2^512 mod n */
.set S_FRAME, 1008
.set S_V, S_ML + 24
.set S_SEP, S_ML + 56
/* After seeding, the largest message is V || 0. Reuse the tail for
 * the first usable (unreduced x, s), pending the final status check. */
.set S_PICK, S_ML + 64

/* K or V (dst) = HMAC-SHA-256 with key K of the first count bytes of the message. */
.macro HMAC_STEP count, dst
    .if \count
    mov     x9, #\count
    .endif
    str     x9, [sp, #S_ML + CRYPTO_BYTES_COUNT]
    mov     x9, #200
    str     x9, [sp, #S_SCR]
    add     x0, sp, #S_KL
    add     x1, sp, #S_ML
    add     x2, sp, #S_SCR
    add     x3, sp, #S_OUT
    CALL_GLOBAL crypto_hmac_sha256
    add     x15, sp, #S_OUT
    add     x16, sp, #\dst
    ldp     x9, x10, [x15]
    ldp     x11, x12, [x15, #16]
    stp     x9, x10, [x16]
    stp     x11, x12, [x16, #16]
.endm

/*
 * crypto_secp256k1_sign(private_key, hash, signature) -> status
 * x19 private_key, x20 hash, x21 signature, x25 p record, x26 n record.
 * The nonce follows RFC 6979 section 3.2 with HMAC-SHA-256, qlen = hlen = 256.
 */
FUNCTION crypto_secp256k1_sign
    ENTER   0, S_FRAME
    mov     x19, x0
    mov     x20, x1
    mov     x21, x2
    adr     x25, 320f
    adr     x26, 321f
    LOAD_BE x19
    BELOW   x26
    orr     x13, x9, x10
    orr     x14, x11, x12
    orr     x13, x13, x14
    csel    x13, x13, xzr, lo
    mov     x0, #CRYPTO_INVALID_PRIVATE_KEY
    cbz     x13, 9f
    add     x15, sp, #S_D
    STORE_LIMBS x15
    LOAD_BE x20
    REDUCE_N x26
    add     x15, sp, #S_Z
    STORE_LIMBS x15
    str     xzr, [sp, #S_PICK + 56]         /* initialize unused message room */
    add     x15, sp, #(S_ML + 24 + 33 + 32)  /* bits2octets(h) */
    STORE_BE x15
    ldp     x9, x10, [x19]                  /* int2octets(x): the key bytes */
    ldp     x11, x12, [x19, #16]
    add     x15, sp, #(S_ML + 24 + 33)
    stp     x9, x10, [x15]
    stp     x11, x12, [x15, #16]
    SET_ONE S_ONE
    add     x16, sp, #0
    COPY    x16, S_R2, x26, CRYPTO_SECP256K1_MOD_R2
    LOAD_G  S_G
    mov     x9, #(CRYPTO_BYTES_FIXED + 32)  /* K = 0x00 * 32 */
    str     x9, [sp, #S_KL + CRYPTO_BYTES_SIZE]
    mov     x9, #CRYPTO_BYTES_FIXED
    str     x9, [sp, #S_KL + CRYPTO_BYTES_OFFSET]
    mov     x9, #32
    str     x9, [sp, #S_KL + CRYPTO_BYTES_COUNT]
    stp     xzr, xzr, [sp, #S_KL + 24]
    stp     xzr, xzr, [sp, #S_KL + 40]
    mov     x9, #128                        /* V = 0x01 * 32 */
    str     x9, [sp, #S_ML + CRYPTO_BYTES_SIZE]
    mov     x9, #CRYPTO_BYTES_FIXED
    str     x9, [sp, #S_ML + CRYPTO_BYTES_OFFSET]
    mov     x9, #0x0101010101010101
    stp     x9, x9, [sp, #S_V]
    stp     x9, x9, [sp, #S_V + 16]
    strb    wzr, [sp, #S_SEP]
    HMAC_STEP 97, (S_KL + 24)
    HMAC_STEP 32, S_V
    mov     x23, #0                         /* selected */
    mov     x24, #(CRYPTO_SECP256K1_MAX_NONCES + 1)
    mov     w10, #1                         /* second seed separator */
    mov     x9, #97
3:  strb    w10, [sp, #S_SEP]
    HMAC_STEP 0, (S_KL + 24)
    HMAC_STEP 32, S_V
    subs    x24, x24, #1
    b.eq    5f

    /* Invalid candidates use one and cannot be selected. */
    HMAC_STEP 32, S_V
    add     x15, sp, #S_V
    LOAD_BE x15
    BELOW   x26
    orr     x13, x9, x10
    orr     x14, x11, x12
    orr     x13, x13, x14
    ccmp    x13, #0, #4, lo
    cset    x22, ne
    csinc   x9, x9, xzr, ne
    csel    x10, x10, xzr, ne
    csel    x11, x11, xzr, ne
    csel    x12, x12, xzr, ne
    add     x15, sp, #S_K
    STORE_LIMBS x15
    add     x19, sp, #S_RR
    add     x2, sp, #S_R
    add     x1, sp, #S_K
    add     x0, sp, #S_G
    bl      crypto_secp256k1_point_mul
    add     x0, sp, #S_R
    add     x1, sp, #S_XY
    bl      crypto_secp256k1_point_affine
    add     x15, sp, #S_XY                  /* r = x mod n */
    LOAD_LIMBS x15
    REDUCE_N x26
    orr     x13, x9, x10
    orr     x14, x11, x12
    orr     x20, x13, x14
    cmp     x20, #0
    csel    x22, x22, xzr, ne
    STORE_LIMBS x19
    FMUL    S_T1, S_RR, S_R2, x26           /* s = k^-1 (z + r d) mod n, Montgomery form */
    FMUL    S_T2, S_D, S_R2, x26
    FMUL    S_T3, S_T1, S_T2, x26
    FMUL    S_T2, S_Z, S_R2, x26
    FADD    S_S, S_T3, S_T2, x26
    FMUL    S_T2, S_K, S_R2, x26
    add     x0, sp, #S_T2
    adr     x1, 327f
    mov     x2, x26
    add     x3, sp, #S_T3
    bl      crypto_secp256k1_mod_pow
    FMUL    S_T1, S_T3, S_S, x26
    FMUL    S_S, S_T1, S_ONE, x26
    add     x15, sp, #S_S
    LOAD_LIMBS x15
    add     x15, sp, #S_XY + 32
    STORE_LIMBS x15
    orr     x13, x9, x10
    orr     x14, x11, x12
    orr     x13, x13, x14
    cmp     x13, #0
    csel    x22, x22, xzr, ne
    bic     x22, x22, x23                   /* take = usable AND NOT selected */
    orr     x23, x23, x22
    add     x13, sp, #S_XY
    add     x14, sp, #S_PICK
    mov     x15, #64
4:  sub     x15, x15, #8
    ldr     x9, [x13, x15]
    ldr     x10, [x14, x15]
    cmp     x22, #0
    csel    x9, x9, x10, ne
    str     x9, [x14, x15]
    cbnz    x15, 4b
    mov     w10, #0                         /* advance even on the last draw */
    mov     x9, #33
    b       3b

5:  mov     x0, #CRYPTO_SECP256K1_NO_NONCE
    cbz     x23, 9f
    add     x15, sp, #S_PICK
    LOAD_LIMBS x15
    BELOW   x26
    mov     x0, #CRYPTO_SECP256K1_UNRECOVERABLE_NONCE
    b.hs    9f
    STORE_BE x21
    add     x15, sp, #S_PICK + 32
    LOAD_LIMBS x15
    ldp     x13, x14, [x26]
    ldp     x15, x16, [x26, #16]
    subs    x13, x13, x9
    sbcs    x14, x14, x10
    sbcs    x15, x15, x11
    sbc     x16, x16, x12
    /* Select min(s, n-s) without branching on s. */
    cmp     x13, x9
    sbcs    xzr, x14, x10
    sbcs    xzr, x15, x11
    sbcs    xzr, x16, x12
    csel    x9, x13, x9, lo
    csel    x10, x14, x10, lo
    csel    x11, x15, x11, lo
    csel    x12, x16, x12, lo
    add     x15, x21, #32
    STORE_BE x15
    mov     x0, #CRYPTO_OK
9:  LEAVE   0, S_FRAME
END_FUNCTION crypto_secp256k1_sign
    .fill 5, 4, 0xd503201f    /* Preserve downstream entry points and relative calls. */

.set V_P, 0
.set V_G, 96
.set V_A, 192
.set V_B, 288
.set V_C, 384
.set V_XY, 480
.set V_RR, 544
.set V_S, 576
.set V_Z, 608
.set V_W, 640
.set V_U1, 672
.set V_U2, 704
.set V_T, 736
.set V_ONE, 768
.set V_R2, 800
.set V_FRAME, 832

/*
 * crypto_secp256k1_verify(public_key, hash, signature, valid) -> status
 * x19 public_key, x20 hash, x21 signature, x22 valid, x23 the result,
 * x26 n record. Valid when 1 <= r, s < n, s <= (n - 1) / 2 and
 * x(u1 G + u2 Q) mod n = r, with u1 = z / s and u2 = r / s.
 */
FUNCTION crypto_secp256k1_verify
    ENTER   0, V_FRAME
    mov     x19, x0
    mov     x20, x1
    mov     x21, x2
    mov     x22, x3
    adr     x26, 321f
    add     x1, sp, #V_P
    mov     x0, x19
    bl      crypto_secp256k1_lift_x
    cbnz    x0, 9f
    mov     x23, #0
    LOAD_BE x21
    IF_ZERO 7f
    BELOW   x26
    b.hs    7f
    add     x15, sp, #V_RR
    STORE_LIMBS x15
    add     x15, x21, #32
    LOAD_BE x15
    IF_ZERO 7f
    adr     x17, 328f
    ldp     x13, x14, [x17]
    ldp     x15, x16, [x17, #16]
    cmp     x13, x9
    sbcs    xzr, x14, x10
    sbcs    xzr, x15, x11
    sbcs    xzr, x16, x12
    b.lo    7f
    add     x15, sp, #V_S
    STORE_LIMBS x15
    LOAD_BE x20
    REDUCE_N x26
    add     x15, sp, #V_Z
    STORE_LIMBS x15
    SET_ONE V_ONE
    add     x16, sp, #0
    COPY    x16, V_R2, x26, CRYPTO_SECP256K1_MOD_R2
    LOAD_G  V_G
    FMUL    V_T, V_S, V_R2, x26
    add     x0, sp, #V_T
    adr     x1, 327f
    mov     x2, x26
    add     x3, sp, #V_W
    bl      crypto_secp256k1_mod_pow
    FMUL    V_T, V_Z, V_R2, x26
    FMUL    V_S, V_T, V_W, x26
    FMUL    V_U1, V_S, V_ONE, x26
    FMUL    V_T, V_RR, V_R2, x26
    FMUL    V_S, V_T, V_W, x26
    FMUL    V_U2, V_S, V_ONE, x26
    add     x2, sp, #V_A
    add     x1, sp, #V_U1
    add     x0, sp, #V_G
    bl      crypto_secp256k1_point_mul
    add     x2, sp, #V_B
    add     x1, sp, #V_U2
    add     x0, sp, #V_P
    bl      crypto_secp256k1_point_mul
    add     x0, sp, #V_A
    add     x1, sp, #V_B
    add     x2, sp, #V_C
    bl      crypto_secp256k1_point_add
    add     x0, sp, #V_C
    add     x1, sp, #V_XY
    bl      crypto_secp256k1_point_affine
    add     x15, sp, #V_XY
    LOAD_LIMBS x15
    REDUCE_N x26
    add     x15, sp, #V_RR
    ldp     x13, x14, [x15]
    ldp     x15, x16, [x15, #16]
    eor     x9, x9, x13
    eor     x10, x10, x14
    eor     x11, x11, x15
    eor     x12, x12, x16
    orr     x9, x9, x10
    orr     x11, x11, x12
    orr     x9, x9, x11
    cmp     x9, #0
    cset    x23, eq
7:  str     x23, [x22]
    mov     x0, #CRYPTO_OK
9:  LEAVE   0, V_FRAME
END_FUNCTION crypto_secp256k1_verify

/* ---------------------------------------------------------------- Points */

.set L_X, 0
.set L_RHS, 32
.set L_Y, 64
.set L_T, 96
.set L_ONE, 128
.set L_ZERO, 160
.set L_FRAME, 192

/*
 * crypto_secp256k1_lift_x(public_key, point) -> status: the point of a
 * compressed public key (SEC 1 section 2.3.4), with Z = 1. x19 point,
 * x20 public_key, x21 prefix byte, x28 p record.
 */
LOCAL_FUNCTION crypto_secp256k1_lift_x
    ENTER   0, L_FRAME
    mov     x19, x1
    mov     x20, x0
    adr     x28, 320f
    mov     x0, #CRYPTO_INVALID_PUBLIC_KEY
    ldrb    w21, [x20]
    sub     w9, w21, #2
    cmp     w9, #1
    b.hi    9f
    add     x15, x20, #1
    LOAD_BE x15
    BELOW   x28
    b.hs    9f
    add     x15, sp, #L_X
    STORE_LIMBS x15
    add     x0, sp, #L_X
    add     x1, x28, #CRYPTO_SECP256K1_MOD_R2
    mov     x2, x28
    mov     x3, x19                         /* X = x in Montgomery form */
    bl      crypto_secp256k1_mod_mul
    mov     x0, x19
    mov     x1, x19
    mov     x2, x28
    add     x3, sp, #L_RHS                  /* x^3 + 7 */
    bl      crypto_secp256k1_mod_mul
    add     x0, sp, #L_RHS
    mov     x1, x19
    mov     x2, x28
    add     x3, sp, #L_T
    bl      crypto_secp256k1_mod_mul
    add     x0, sp, #L_T
    adr     x1, 324f
    mov     x2, x28
    add     x3, sp, #L_RHS
    bl      crypto_secp256k1_mod_add
    add     x0, sp, #L_RHS
    adr     x1, 326f
    mov     x2, x28
    add     x3, sp, #L_Y                    /* y = (x^3 + 7)^((p + 1) / 4) */
    bl      crypto_secp256k1_mod_pow
    FMUL    L_T, L_Y, L_Y
    add     x15, sp, #L_T
    LOAD_LIMBS x15
    add     x15, sp, #L_RHS
    ldp     x13, x14, [x15]
    ldp     x15, x16, [x15, #16]
    eor     x9, x9, x13
    eor     x10, x10, x14
    eor     x11, x11, x15
    eor     x12, x12, x16
    orr     x9, x9, x10
    orr     x11, x11, x12
    orr     x9, x9, x11
    mov     x0, #CRYPTO_INVALID_PUBLIC_KEY
    cbnz    x9, 9f                          /* no square root: x is not on the curve */
    SET_ONE L_ONE
    FMUL    L_T, L_Y, L_ONE
    COPY    x19, 32, sp, L_Y
    ldr     x9, [sp, #L_T]
    eor     x9, x9, x21
    tbz     x9, #0, 3f
    SET_ZERO L_ZERO                         /* the other root, p - y */
    add     x0, sp, #L_ZERO
    add     x1, sp, #L_Y
    mov     x2, x28
    add     x3, x19, #32
    bl      crypto_secp256k1_mod_sub
3:  COPY    x19, 64, x28, CRYPTO_SECP256K1_MOD_ONE
    mov     x0, #CRYPTO_OK
9:  LEAVE   0, L_FRAME
END_FUNCTION crypto_secp256k1_lift_x

.set M_R, 0
.set M_T, 96
.set M_P, 192

/*
 * crypto_secp256k1_point_mul(base, scalar, point) -> status: point = scalar * base.
 * scalar: 4 limbs. For each bit from 255 down: T = 2R, R = T + base, and R
 * takes T where the bit is 0, through a mask. x19 point, x20 scalar, x21 bit.
 */
LOCAL_FUNCTION crypto_secp256k1_point_mul
    ENTER   0, 288
    mov     x19, x2
    mov     x20, x1
    adr     x28, 320f
    COPY    sp, M_P, x0, 0
    COPY    sp, (M_P + 32), x0, 32
    COPY    sp, (M_P + 64), x0, 64
    stp     xzr, xzr, [sp, #M_R]            /* R = (0 : 1 : 0), the point at infinity */
    stp     xzr, xzr, [sp, #M_R + 16]
    COPY    sp, (M_R + 32), x28, CRYPTO_SECP256K1_MOD_ONE
    stp     xzr, xzr, [sp, #M_R + 64]
    stp     xzr, xzr, [sp, #M_R + 80]
    mov     x21, #255
1:  mov     x0, sp
    add     x1, sp, #M_T
    bl      crypto_secp256k1_point_double
    add     x0, sp, #M_T
    add     x1, sp, #M_P
    mov     x2, sp
    bl      crypto_secp256k1_point_add
    lsr     x9, x21, #6
    ldr     x10, [x20, x9, lsl #3]
    lsr     x10, x10, x21
    and     x10, x10, #1
    sub     x10, x10, #1
    mov     x9, #0
    add     x11, sp, #M_T
2:  ldr     x12, [sp, x9]
    ldr     x13, [x11, x9]
    eor     x13, x13, x12
    and     x13, x13, x10
    eor     x12, x12, x13
    str     x12, [sp, x9]
    add     x9, x9, #8
    cmp     x9, #96
    b.lo    2b
    subs    x21, x21, #1
    b.ge    1b
    COPY    x19, 0, sp, M_R
    COPY    x19, 32, sp, (M_R + 32)
    COPY    x19, 64, sp, (M_R + 64)
    LEAVE   0, 288
END_FUNCTION crypto_secp256k1_point_mul

.set A_X1, 0
.set A_Y1, 32
.set A_Z1, 64
.set A_X2, 96
.set A_Y2, 128
.set A_Z2, 160
.set A_T0, 192
.set A_T1, 224
.set A_T2, 256
.set A_T3, 288
.set A_T4, 320
.set A_X3, 352
.set A_Y3, 384
.set A_Z3, 416
.set A_FRAME, 448

/*
 * crypto_secp256k1_point_add(first, second, point) -> status: point = first + second,
 * Renes-Costello-Batina algorithm 7 with a = 0 and b3 = 21. The result is
 * disjoint from both inputs. x19 point, x27 b3, x28 p record.
 */
LOCAL_FUNCTION crypto_secp256k1_point_add
    ENTER   0, A_FRAME
    mov     x19, x2
    adr     x28, 320f
    adr     x27, 323f
    COPY    sp, A_X1, x0, 0
    COPY    sp, A_Y1, x0, 32
    COPY    sp, A_Z1, x0, 64
    COPY    sp, A_X2, x1, 0
    COPY    sp, A_Y2, x1, 32
    COPY    sp, A_Z2, x1, 64
    FMUL    A_T0, A_X1, A_X2                /* 1 */
    FMUL    A_T1, A_Y1, A_Y2                /* 2 */
    FMUL    A_T2, A_Z1, A_Z2                /* 3 */
    FADD    A_T3, A_X1, A_Y1                /* 4 */
    FADD    A_T4, A_X2, A_Y2                /* 5 */
    FMUL    A_Y3, A_T3, A_T4                /* 6 */
    FADD    A_T4, A_T0, A_T1                /* 7 */
    FSUB    A_Z3, A_Y3, A_T4                /* 8 */
    FADD    A_T4, A_Y1, A_Z1                /* 9 */
    FADD    A_X3, A_Y2, A_Z2                /* 10 */
    FMUL    A_T3, A_T4, A_X3                /* 11 */
    FADD    A_X3, A_T1, A_T2                /* 12 */
    FSUB    A_Y2, A_T3, A_X3                /* 13 */
    FADD    A_X3, A_X1, A_Z1                /* 14 */
    FADD    A_Y3, A_X2, A_Z2                /* 15 */
    FMUL    A_X1, A_X3, A_Y3                /* 16 */
    FADD    A_Y3, A_T0, A_T2                /* 17 */
    FSUB    A_T4, A_X1, A_Y3                /* 18 */
    FADD    A_X3, A_T0, A_T0                /* 19 */
    FADD    A_Z2, A_X3, A_T0                /* 20 */
    FMULB3  A_X1, A_T2                      /* 21 */
    FADD    A_X3, A_T1, A_X1                /* 22 */
    FSUB    A_Y3, A_T1, A_X1                /* 23 */
    FMULB3  A_Y1, A_T4                      /* 24 */
    FMUL    A_T3, A_Y2, A_Y1                /* 25 */
    FMUL    A_T2, A_Z3, A_Y3                /* 26 */
    FSUB    A_T0, A_T2, A_T3                /* 27 */
    FMUL    A_T4, A_Y1, A_Z2                /* 28 */
    FMUL    A_T3, A_Y3, A_X3                /* 29 */
    FADD    A_T1, A_T3, A_T4                /* 30 */
    FMUL    A_T3, A_Z2, A_Z3                /* 31 */
    FMUL    A_X1, A_X3, A_Y2                /* 32 */
    FADD    A_T2, A_X1, A_T3                /* 33 */
    COPY    x19, 0, sp, A_T0
    COPY    x19, 32, sp, A_T1
    COPY    x19, 64, sp, A_T2
    LEAVE   0, A_FRAME
END_FUNCTION crypto_secp256k1_point_add

.set D_X, 0
.set D_Y, 32
.set D_Z, 64
.set D_T0, 96
.set D_T1, 128
.set D_T2, 160
.set D_X3, 192
.set D_Y3, 224
.set D_Z3, 256
.set D_FRAME, 288

/*
 * crypto_secp256k1_point_double(base, point) -> status: point = 2 * base,
 * Renes-Costello-Batina algorithm 9 with a = 0 and b3 = 21. The output is disjoint from base.
 * x19 point, x27 b3, x28 p record.
 */
LOCAL_FUNCTION crypto_secp256k1_point_double
    ENTER   0, D_FRAME
    mov     x19, x1
    adr     x28, 320f
    adr     x27, 323f
    COPY    sp, D_X, x0, 0
    COPY    sp, D_Y, x0, 32
    COPY    sp, D_Z, x0, 64
    FMUL    D_T0, D_Y, D_Y                  /* 1 */
    FADD    D_T2, D_T0, D_T0                /* 2 */
    FADD    D_X3, D_T2, D_T2                /* 3 */
    FADD    D_T2, D_X3, D_X3                /* 4 */
    FMUL    D_X3, D_Y, D_Z                  /* 5 */
    FMUL    D_Z3, D_Z, D_Z                  /* 6 */
    FMULB3  D_Z, D_Z3                      /* 7 */
    FMUL    D_T1, D_Z, D_T2                /* 8 */
    FADD    D_Y3, D_T0, D_Z                /* 9 */
    FMUL    D_Z3, D_X3, D_T2                /* 10 */
    FADD    D_X3, D_Z, D_Z                /* 11 */
    FADD    D_T2, D_X3, D_Z                /* 12 */
    FSUB    D_X3, D_T0, D_T2                /* 13 */
    FMUL    D_T2, D_X3, D_Y3                /* 14 */
    FADD    D_Y3, D_T1, D_T2                /* 15 */
    FMUL    D_T0, D_X, D_Y                  /* 16 */
    FMUL    D_T1, D_X3, D_T0                /* 17 */
    FADD    D_X3, D_T1, D_T1                /* 18 */
    COPY    x19, 0, sp, D_X3
    COPY    x19, 32, sp, D_Y3
    COPY    x19, 64, sp, D_Z3
    LEAVE   0, D_FRAME
END_FUNCTION crypto_secp256k1_point_double

/*
 * crypto_secp256k1_point_affine(point, xy) -> status: x = X / Z and y = Y / Z as plain
 * limbs at xy and xy + 32. The point at infinity gives 0, 0.
 * x19 xy, x20 point, x21 p record. 1 / Z at sp, 1 at sp + 32, decoded inverse at sp + 64.
 */
LOCAL_FUNCTION crypto_secp256k1_point_affine
    ENTER   0, 96, 1
    mov     x19, x1
    mov     x20, x0
    adr     x21, 320f
    mov     x9, #1
    stp     x9, xzr, [sp, #32]
    stp     xzr, xzr, [sp, #48]
    add     x0, x20, #64
    adr     x1, 325f
    mov     x2, x21
    mov     x3, sp
    bl      crypto_secp256k1_mod_pow
    mov     x0, sp
    add     x1, sp, #32
    mov     x2, x21
    add     x3, sp, #64
    bl      crypto_secp256k1_mod_mul
    mov     x0, x20
    add     x1, sp, #64
    mov     x2, x21
    mov     x3, x19
    bl      crypto_secp256k1_mod_mul
    add     x0, x20, #32
    add     x1, sp, #64
    mov     x2, x21
    add     x3, x19, #32
    bl      crypto_secp256k1_mod_mul
    LEAVE   0, 96, 1
END_FUNCTION crypto_secp256k1_point_affine

/* ---------------------------------------------------------------- Modular arithmetic */

/*
 * crypto_secp256k1_mod_pow(base, exponent, modulus, result) -> 0: base^exponent
 * in Montgomery form, by squaring and multiplying from bit 255 down. The
 * exponent is public. x19 result, x20 exponent, x21 modulus, x22 bit.
 * base at sp, running value at sp + 32, square at sp + 64.
 */
LOCAL_FUNCTION crypto_secp256k1_mod_pow
    ENTER   0, 96
    mov     x19, x3
    mov     x20, x1
    mov     x21, x2
    COPY    sp, 0, x0, 0
    COPY    sp, 32, x21, CRYPTO_SECP256K1_MOD_ONE
    mov     x22, #255
1:  add     x0, sp, #32
    add     x1, sp, #32
    mov     x2, x21
    add     x3, sp, #64
    bl      crypto_secp256k1_mod_mul
    COPY    sp, 32, sp, 64
    lsr     x9, x22, #6
    ldr     x10, [x20, x9, lsl #3]
    lsr     x10, x10, x22
    tbz     x10, #0, 2f
    add     x0, sp, #64
    mov     x1, sp
    mov     x2, x21
    add     x3, sp, #32
    bl      crypto_secp256k1_mod_mul
2:  subs    x22, x22, #1
    b.ge    1b
    COPY    x19, 0, sp, 32
    mov     x0, #CRYPTO_OK
    LEAVE   0, 96
END_FUNCTION crypto_secp256k1_mod_pow

/*
 * crypto_secp256k1_mod_mul(a, b, modulus, result) -> 0: a * b / 2^256 mod m, for
 * a, b < m (CIOS). result may be a or b.
 * a x4 to x7, T x8 to x13, b_i x14, q x15, product x16, m_j x17.
 */
LOCAL_FUNCTION crypto_secp256k1_mod_mul
    UNWIND_END_PROLOGUE
    mov     x4, x0
    mov     x0, x3
    mov     x3, x2
    mov     x2, x1
    mov     x1, x4
    ldp     x4, x5, [x1]
    ldp     x6, x7, [x1, #16]
    mov     x8, #0
    mov     x9, #0
    mov     x10, #0
    mov     x11, #0
    mov     x12, #0
    mov     x13, #0
    .irp off, 0, 8, 16, 24
    ldr     x14, [x2, #\off]                /* T += a * b_i */
    mul     x16, x4, x14
    adds    x8, x8, x16
    mul     x16, x5, x14
    adcs    x9, x9, x16
    mul     x16, x6, x14
    adcs    x10, x10, x16
    mul     x16, x7, x14
    adcs    x11, x11, x16
    adcs    x12, x12, xzr
    adc     x13, xzr, xzr
    umulh   x16, x4, x14
    adds    x9, x9, x16
    umulh   x16, x5, x14
    adcs    x10, x10, x16
    umulh   x16, x6, x14
    adcs    x11, x11, x16
    umulh   x16, x7, x14
    adcs    x12, x12, x16
    adc     x13, x13, xzr
    ldr     x15, [x3, #CRYPTO_SECP256K1_MOD_INVERSE]
    mul     x15, x8, x15                    /* q = T0 * -m^-1 mod 2^64 */
    ldr     x17, [x3]                       /* T = (T + q * m) / 2^64 */
    mul     x16, x15, x17
    adds    xzr, x8, x16
    ldr     x17, [x3, #8]
    mul     x16, x15, x17
    adcs    x8, x9, x16
    ldr     x17, [x3, #16]
    mul     x16, x15, x17
    adcs    x9, x10, x16
    ldr     x17, [x3, #24]
    mul     x16, x15, x17
    adcs    x10, x11, x16
    adcs    x11, x12, xzr
    adc     x12, x13, xzr
    ldr     x17, [x3]
    umulh   x16, x15, x17
    adds    x8, x8, x16
    ldr     x17, [x3, #8]
    umulh   x16, x15, x17
    adcs    x9, x9, x16
    ldr     x17, [x3, #16]
    umulh   x16, x15, x17
    adcs    x10, x10, x16
    ldr     x17, [x3, #24]
    umulh   x16, x15, x17
    adcs    x11, x11, x16
    adc     x12, x12, xzr
    .endr
    ldp     x4, x5, [x3]                    /* T - m when T >= m */
    ldp     x6, x7, [x3, #16]
    subs    x4, x8, x4
    sbcs    x5, x9, x5
    sbcs    x6, x10, x6
    sbcs    x7, x11, x7
    sbcs    xzr, x12, xzr
    csel    x8, x4, x8, hs
    csel    x9, x5, x9, hs
    csel    x10, x6, x10, hs
    csel    x11, x7, x11, hs
    stp     x8, x9, [x0]
    stp     x10, x11, [x0, #16]
    mov     x0, #CRYPTO_OK
    ret
END_FUNCTION crypto_secp256k1_mod_mul

/* crypto_secp256k1_mod_add(a, b, modulus, result) -> 0: a + b mod m, for a, b < m. */
LOCAL_FUNCTION crypto_secp256k1_mod_add
    UNWIND_END_PROLOGUE
    ldp     x4, x5, [x0]
    ldp     x6, x7, [x0, #16]
    ldp     x8, x9, [x1]
    ldp     x10, x11, [x1, #16]
    adds    x4, x4, x8
    adcs    x5, x5, x9
    adcs    x6, x6, x10
    adcs    x7, x7, x11
    adc     x12, xzr, xzr
    ldp     x8, x9, [x2]
    ldp     x10, x11, [x2, #16]
    subs    x8, x4, x8
    sbcs    x9, x5, x9
    sbcs    x10, x6, x10
    sbcs    x11, x7, x11
    sbcs    xzr, x12, xzr
    csel    x4, x8, x4, hs
    csel    x5, x9, x5, hs
    csel    x6, x10, x6, hs
    csel    x7, x11, x7, hs
    stp     x4, x5, [x3]
    stp     x6, x7, [x3, #16]
    mov     x0, #CRYPTO_OK
    ret
END_FUNCTION crypto_secp256k1_mod_add

/* crypto_secp256k1_mod_sub(a, b, modulus, result) -> 0: a - b mod m, for a, b < m. */
LOCAL_FUNCTION crypto_secp256k1_mod_sub
    UNWIND_END_PROLOGUE
    ldp     x4, x5, [x0]
    ldp     x6, x7, [x0, #16]
    ldp     x8, x9, [x1]
    ldp     x10, x11, [x1, #16]
    subs    x4, x4, x8
    sbcs    x5, x5, x9
    sbcs    x6, x6, x10
    sbcs    x7, x7, x11
    sbc     x12, xzr, xzr                   /* all ones on a borrow */
    ldp     x8, x9, [x2]
    ldp     x10, x11, [x2, #16]
    and     x8, x8, x12
    and     x9, x9, x12
    and     x10, x10, x12
    and     x11, x11, x12
    adds    x4, x4, x8
    adcs    x5, x5, x9
    adcs    x6, x6, x10
    adc     x7, x7, x11
    stp     x4, x5, [x3]
    stp     x6, x7, [x3, #16]
    mov     x0, #CRYPTO_OK
    ret
END_FUNCTION crypto_secp256k1_mod_sub

/* ---------------------------------------------------------------- Constants (SEC 2 section 2.4.1) */

    .p2align 3
/* p = 2^256 - 2^32 - 977: p, -p^-1 mod 2^64, 2^256 mod p, 2^512 mod p. */
320:
    .quad   0xFFFFFFFEFFFFFC2F, 0xFFFFFFFFFFFFFFFF, 0xFFFFFFFFFFFFFFFF, 0xFFFFFFFFFFFFFFFF
    .quad   0xD838091DD2253531
    .quad   0x00000001000003D1, 0x0000000000000000, 0x0000000000000000, 0x0000000000000000
    .quad   0x000007A2000E90A1, 0x0000000000000001, 0x0000000000000000, 0x0000000000000000
/* n, the group order: n, -n^-1 mod 2^64, 2^256 mod n, 2^512 mod n. */
321:
    .quad   0xBFD25E8CD0364141, 0xBAAEDCE6AF48A03B, 0xFFFFFFFFFFFFFFFE, 0xFFFFFFFFFFFFFFFF
    .quad   0x4B0DFF665588B13F
    .quad   0x402DA1732FC9BEBF, 0x4551231950B75FC4, 0x0000000000000001, 0x0000000000000000
    .quad   0x896CF21467D7D140, 0x741496C20E7CF878, 0xE697F5E45BCD07C6, 0x9D671CD581C69BC5
/* G: x, then y, in Montgomery form. */
322:
    .quad   0xD7362E5A487E2097, 0x231E295329BC66DB, 0x979F48C033FD129C, 0x9981E643E9089F48
    .quad   0xB15EA6D2D3DBABE2, 0x8DFC5D5D1F1DC64D, 0x70B6B59AAC19C136, 0xCF3F851FD4A582D6
/* b3 = 3 * 7 = 21, in Montgomery form. */
323:
    .quad   0x0000001500005025, 0x0000000000000000, 0x0000000000000000, 0x0000000000000000
/* b = 7, in Montgomery form. */
324:
    .quad   0x0000000700001AB7, 0x0000000000000000, 0x0000000000000000, 0x0000000000000000
/* p - 2: the exponent of 1 / a mod p. */
325:
    .quad   0xFFFFFFFEFFFFFC2D, 0xFFFFFFFFFFFFFFFF, 0xFFFFFFFFFFFFFFFF, 0xFFFFFFFFFFFFFFFF
/* (p + 1) / 4: the exponent of the square root mod p. */
326:
    .quad   0xFFFFFFFFBFFFFF0C, 0xFFFFFFFFFFFFFFFF, 0xFFFFFFFFFFFFFFFF, 0x3FFFFFFFFFFFFFFF
/* n - 2: the exponent of 1 / a mod n. */
327:
    .quad   0xBFD25E8CD036413F, 0xBAAEDCE6AF48A03B, 0xFFFFFFFFFFFFFFFE, 0xFFFFFFFFFFFFFFFF
/* (n - 1) / 2: the largest low s. */
328:
    .quad   0xDFE92F46681B20A0, 0x5D576E7357A4501D, 0xFFFFFFFFFFFFFFFF, 0x7FFFFFFFFFFFFFFF
