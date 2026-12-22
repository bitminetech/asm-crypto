/*
 * secp256k1 for x86-64 (System V AMD64 psABI): public keys, point
 * decompression, ECDH, and ECDSA signing (RFC 6979 nonces, low s) and
 * verification. AT&T syntax. Baseline x86-64 instructions only.
 * Requirements: docs/reference/secp256k1.md. Layouts: include/secp256k1.inc.
 *
 * Numbers are 4 limbs of 64 bits, least significant first. Products use
 * Montgomery multiplication (CIOS) for both p and n. Points use projective
 * coordinates and the complete formulas of Renes, Costello and Batina
 * (algorithms 7 and 9, a = 0), so no point needs a special case. The scalar
 * multiplication doubles and adds for all 256 bits and picks the sum with a
 * mask. Signing discloses key validity and the final status.
 *
 * Every macro has a named parameter. In a macro without one, the Mach-O
 * assembler reads $0 to $9 as positional arguments.
 */
.set ISA_X86_64, 1
.include "crypto.inc"
.include "secp256k1.inc"
.include "platform.inc"

/*
 * Frame: rbx, rbp, r12-r15, then bytes of locals at rsp. bytes is 8 more
 * than a multiple of 16, so rsp is 16-byte aligned at each call.
 */
/* The compact frame saves rbx, rbp and r15 with a multiple of 16 local bytes. */
.macro ENTER bytes, compact=0
    push    %rbx
    UNWIND_PUSH %rbx
    push    %rbp
    UNWIND_PUSH %rbp
    .if !\compact
    push    %r12
    UNWIND_PUSH %r12
    push    %r13
    UNWIND_PUSH %r13
    push    %r14
    UNWIND_PUSH %r14
    .endif
    push    %r15
    UNWIND_PUSH %r15
    sub     $\bytes, %rsp
    UNWIND_ALLOC \bytes
    UNWIND_END_PROLOGUE
.endm

.macro LEAVE bytes, compact=0
    UNWIND_BEGIN_EPILOGUE
    add     $\bytes, %rsp
    UNWIND_FREE \bytes
    pop     %r15
    UNWIND_POP %r15
    .if !\compact
    pop     %r14
    UNWIND_POP %r14
    pop     %r13
    UNWIND_POP %r13
    pop     %r12
    UNWIND_POP %r12
    .endif
    pop     %rbp
    UNWIND_POP %rbp
    pop     %rbx
    UNWIND_POP %rbx
    UNWIND_END_EPILOGUE
    ret
.endm

/* ---------------------------------------------------------------- Macros */

/* fn(rsp + d, rsp + a, rsp + b, modulus record m). */
.macro OP fn, d, a, b, m
    lea     \a(%rsp), %rdi
    lea     \b(%rsp), %rsi
    mov     \m, %rdx
    lea     \d(%rsp), %rcx
    call    \fn
.endm

.macro FMUL d, a, b, m=%r15
    OP      crypto_secp256k1_mod_mul, \d, \a, \b, \m
.endm

/* Use dead input slots for intermediate results so both operands stay read-only. */
.macro FADD d, a, b, m=%r15
    lea     \a(%rsp), %rdi
    lea     \b(%rsp), %rsi
    mov     \m, %rdx
    lea     \d(%rsp), %rcx
    call    crypto_secp256k1_mod_add
.endm

.macro FSUB d, a, b, m=%r15
    lea     \a(%rsp), %rdi
    lea     \b(%rsp), %rsi
    mov     \m, %rdx
    lea     \d(%rsp), %rcx
    call    crypto_secp256k1_mod_sub
.endm

/* rsp + d = b3 * (rsp + a) mod p, with b3 = 21 in Montgomery form at r14. */
.macro FMULB3 d, a
    mov     %r14, %rdi
    lea     \a(%rsp), %rsi
    mov     %r15, %rdx
    lea     \d(%rsp), %rcx
    call    crypto_secp256k1_mod_mul
.endm

/* Copy 32 bytes from soff(src) to doff(dst). Defaults to rax. */
.macro COPY dst, doff, src, soff, tmp=%rax
    .irp i, 0, 8, 16, 24
    mov     \soff+\i(\src), \tmp
    mov     \tmp, \doff+\i(\dst)
    .endr
.endm

/* r8 to r11 = the 32 big-endian bytes at off(src), as limbs. */
.macro LOAD_BE src, off=0
    mov     \off(\src), %r11
    bswap   %r11
    mov     \off+8(\src), %r10
    bswap   %r10
    mov     \off+16(\src), %r9
    bswap   %r9
    mov     \off+24(\src), %r8
    bswap   %r8
.endm

/* The limbs r8 to r11 as 32 big-endian bytes at off(dst). Uses rax. */
.macro STORE_BE dst, off=0
    mov     %r11, %rax
    bswap   %rax
    mov     %rax, \off(\dst)
    mov     %r10, %rax
    bswap   %rax
    mov     %rax, \off+8(\dst)
    mov     %r9, %rax
    bswap   %rax
    mov     %rax, \off+16(\dst)
    mov     %r8, %rax
    bswap   %rax
    mov     %rax, \off+24(\dst)
.endm

.macro LOAD_LIMBS src, off=0
    mov     \off(\src), %r8
    mov     \off+8(\src), %r9
    mov     \off+16(\src), %r10
    mov     \off+24(\src), %r11
.endm

.macro STORE_LIMBS dst, off=0
    mov     %r8, \off(\dst)
    mov     %r9, \off+8(\dst)
    mov     %r10, \off+16(\dst)
    mov     %r11, \off+24(\dst)
.endm

/* Carry set when the limbs r8 to r11 are below the 4 limbs at m. Uses rax. */
.macro BELOW m
    mov     %r8, %rax
    sub     (\m), %rax
    mov     %r9, %rax
    sbb     8(\m), %rax
    mov     %r10, %rax
    sbb     16(\m), %rax
    mov     %r11, %rax
    sbb     24(\m), %rax
.endm

/* Jump to label when the limbs r8 to r11 are all zero. Uses rcx. */
.macro IF_ZERO label
    mov     %r8, %rcx
    or      %r9, %rcx
    or      %r10, %rcx
    or      %r11, %rcx
    jz      \label
.endm

/* The limbs r8 to r11 minus n when they are n or more (they are below 2n). Uses rax, rcx, rdx, rsi. */
.macro REDUCE_N m
    mov     %r8, %rax
    sub     (\m), %rax
    mov     %r9, %rdx
    sbb     8(\m), %rdx
    mov     %r10, %rcx
    sbb     16(\m), %rcx
    mov     %r11, %rsi
    sbb     24(\m), %rsi
    cmovnc  %rax, %r8
    cmovnc  %rdx, %r9
    cmovnc  %rcx, %r10
    cmovnc  %rsi, %r11
.endm

/* The point G at rsp + off: x, y and Z = 1, in Montgomery form. Uses rax, rdx. */
.macro LOAD_G off
    lea     322f(%rip), %rdx
    COPY    %rsp, \off, %rdx, 0
    COPY    %rsp, \off+32, %rdx, 32
    lea     320f(%rip), %rdx
    COPY    %rsp, \off+64, %rdx, CRYPTO_SECP256K1_MOD_ONE
.endm

/* The 32 bytes at rsp + off = the number 1, or 0. */
.macro SET_ONE off
    movq    $1, \off(%rsp)
    movq    $0, \off+8(%rsp)
    movq    $0, \off+16(%rsp)
    movq    $0, \off+24(%rsp)
.endm

.macro SET_ZERO off
    movq    $0, \off(%rsp)
    movq    $0, \off+8(%rsp)
    movq    $0, \off+16(%rsp)
    movq    $0, \off+24(%rsp)
.endm

/* Store the compressed point: prefix 2 or 3 from the parity of y, then x, from the affine x, y at rsp + off. */
.macro STORE_COMPRESSED dst, off
    mov     \off+32(%rsp), %rax
    and     $1, %eax
    or      $2, %eax
    mov     %al, (\dst)
    LOAD_LIMBS %rsp, \off
    STORE_BE \dst, 1
.endm

/* ---------------------------------------------------------------- Public keys and ECDH */

.set K_D, 0
.set K_G, 32
.set K_Q, 128
.set K_XY, 224
.set K_FRAME, 296

/*
 * crypto_secp256k1_public_key(private_key, public_key) -> status
 * rbx private_key, rbp public_key.
 */
FUNCTION crypto_secp256k1_public_key
    ENTER   K_FRAME
    mov     %rdi, %rbx
    mov     %rsi, %rbp
    LOAD_BE %rbx
    /* Reject zero and out-of-range keys at the same branch. */
    mov     %r8, %rcx
    or      %r9, %rcx
    or      %r10, %rcx
    or      %r11, %rcx
    setne   %cl
    lea     321f(%rip), %rdx
    BELOW   %rdx
    setb    %al
    test    %al, %cl
    /* Keep the following linked routines at their existing offsets. */
    mov     %rax, %rax
    mov     $CRYPTO_INVALID_PRIVATE_KEY, %eax
    jz      9f
    STORE_LIMBS %rsp, K_D
    LOAD_G  K_G
    lea     K_Q(%rsp), %rdx
    lea     K_D(%rsp), %rsi
    lea     K_G(%rsp), %rdi
    call    crypto_secp256k1_point_mul
    lea     K_Q(%rsp), %rdi
    lea     K_XY(%rsp), %rsi
    call    crypto_secp256k1_point_affine
    STORE_COMPRESSED %rbp, K_XY
    mov     $CRYPTO_OK, %eax
9:  LEAVE   K_FRAME
END_FUNCTION crypto_secp256k1_public_key

/*
 * crypto_secp256k1_decompress(public_key, point) -> status
 * rbx public_key, rbp point. The point at rsp, x and y at rsp + 96.
 */
FUNCTION crypto_secp256k1_decompress
    ENTER   168
    mov     %rdi, %rbx
    mov     %rsi, %rbp
    mov     %rsp, %rsi
    mov     %rbx, %rdi
    call    crypto_secp256k1_lift_x
    test    %rax, %rax
    jnz     9f
    mov     %rsp, %rdi
    lea     96(%rsp), %rsi
    call    crypto_secp256k1_point_affine
    LOAD_LIMBS %rsp, 96
    STORE_BE %rbp, 0
    LOAD_LIMBS %rsp, 128
    STORE_BE %rbp, 32
    mov     $CRYPTO_OK, %eax
9:  LEAVE   168
END_FUNCTION crypto_secp256k1_decompress

.set E_P, 32
.set E_S, 128
.set E_D, 0
.set E_XY, 224
.set E_FRAME, 296

/*
 * crypto_secp256k1_ecdh(public_key, private_key, shared) -> status
 * r12 public_key, rbx private_key, rbp shared.
 */
FUNCTION crypto_secp256k1_ecdh
    ENTER   E_FRAME
    mov     %rdi, %r12
    mov     %rsi, %rbx
    mov     %rdx, %rbp
    lea     E_P(%rsp), %rsi
    mov     %r12, %rdi
    call    crypto_secp256k1_lift_x
    test    %rax, %rax
    jnz     9f
    LOAD_BE %rbx
    /* Reject zero and out-of-range keys at the same branch. */
    mov     %r8, %rcx
    or      %r9, %rcx
    or      %r10, %rcx
    or      %r11, %rcx
    setne   %cl
    lea     321f(%rip), %rdx
    BELOW   %rdx
    setb    %al
    test    %al, %cl
    /* Keep the following linked routines at their existing offsets. */
    mov     %rax, %rax
    mov     $CRYPTO_INVALID_PRIVATE_KEY, %eax
    jz      9f
    STORE_LIMBS %rsp, E_D
    lea     E_S(%rsp), %rdx
    lea     E_D(%rsp), %rsi
    lea     E_P(%rsp), %rdi
    call    crypto_secp256k1_point_mul
    lea     E_S(%rsp), %rdi
    lea     E_XY(%rsp), %rsi
    call    crypto_secp256k1_point_affine
    STORE_COMPRESSED %rbp, E_XY
    mov     $CRYPTO_OK, %eax
9:  LEAVE   E_FRAME
END_FUNCTION crypto_secp256k1_ecdh
    .fill 15, 1, 0x90        /* Preserve downstream entry points and relative calls. */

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
.set S_FRAME, 1016
.set S_V, S_ML + 24
.set S_SEP, S_ML + 56
/* After seeding, the largest message is V || 0. Reuse the tail for
 * the first usable (unreduced x, s), pending the final status check. */
.set S_PICK, S_ML + 64

/* K or V (dst) = HMAC-SHA-256 with key K of the first count bytes of the message. */
.macro HMAC_STEP count, dst
    .if \count
    movq    $\count, S_ML+CRYPTO_BYTES_COUNT(%rsp)
    .endif
    movq    $200, S_SCR(%rsp)
    lea     S_KL(%rsp), %rdi
    lea     S_ML(%rsp), %rsi
    lea     S_SCR(%rsp), %rdx
    lea     S_OUT(%rsp), %rcx
    CALL_GLOBAL crypto_hmac_sha256
    lea     S_OUT(%rsp), %rdx
    COPY    %rsp, \dst, %rdx, 0
.endm

/*
 * crypto_secp256k1_sign(private_key, hash, signature) -> status
 * r12 private_key then selected, r13 countdown, r14 signature, r15 n record.
 * The nonce follows RFC 6979 section 3.2 with HMAC-SHA-256, qlen = hlen = 256.
 */
FUNCTION crypto_secp256k1_sign
    ENTER   S_FRAME
    mov     %rdi, %r12
    mov     %rdx, %r14
    lea     321f(%rip), %r15
    LOAD_BE %r12
    BELOW   %r15
    sbb     %rdx, %rdx
    mov     %r8, %rcx
    or      %r9, %rcx
    or      %r10, %rcx
    or      %r11, %rcx
    and     %rdx, %rcx
    mov     $CRYPTO_INVALID_PRIVATE_KEY, %eax
    jz      9f
    STORE_LIMBS %rsp, S_D
    LOAD_BE %rsi
    REDUCE_N %r15
    STORE_LIMBS %rsp, S_Z
    xor     %eax, %eax
    mov     %rax, S_PICK+56(%rsp)             /* initialize unused message room */
    STORE_BE %rsp, S_ML+24+33+32            /* bits2octets(h) */
    COPY    %rsp, S_ML+24+33, %r12, 0       /* int2octets(x): the key bytes */
    SET_ONE S_ONE
    COPY    %rsp, S_R2, %r15, CRYPTO_SECP256K1_MOD_R2
    LOAD_G  S_G
    movq    $(CRYPTO_BYTES_FIXED + 32), S_KL+CRYPTO_BYTES_SIZE(%rsp)    /* K = 0x00 * 32 */
    movq    $CRYPTO_BYTES_FIXED, S_KL+CRYPTO_BYTES_OFFSET(%rsp)
    movq    $32, S_KL+CRYPTO_BYTES_COUNT(%rsp)
    SET_ZERO S_KL+24
    movq    $128, S_ML+CRYPTO_BYTES_SIZE(%rsp)                         /* V = 0x01 * 32 */
    movq    $CRYPTO_BYTES_FIXED, S_ML+CRYPTO_BYTES_OFFSET(%rsp)
    movabs  $0x0101010101010101, %rax
    mov     %rax, S_V(%rsp)
    mov     %rax, S_V+8(%rsp)
    mov     %rax, S_V+16(%rsp)
    mov     %rax, S_V+24(%rsp)
    movb    $0, S_SEP(%rsp)
    HMAC_STEP 97, S_KL+24
    HMAC_STEP 32, S_V
    xor     %ebx, %ebx
    inc     %ebx                        /* second seed separator */
    mov     $97, %edx
    mov     $(CRYPTO_SECP256K1_MAX_NONCES + 1), %r13d
    xor     %r12d, %r12d                    /* selected */
3:  mov     %bl, S_SEP(%rsp)
    mov     %rdx, S_ML+CRYPTO_BYTES_COUNT(%rsp)
    HMAC_STEP 0, S_KL+24
    HMAC_STEP 32, S_V
    dec     %r13d
    jz      5f

    /* Draw with a public schedule. Invalid t uses one and cannot win. */
    HMAC_STEP 32, S_V
    LOAD_BE %rsp, S_V
    BELOW   %r15
    sbb     %ebp, %ebp
    mov     %r8, %rcx
    or      %r9, %rcx
    or      %r10, %rcx
    or      %r11, %rcx
    setnz   %al
    and     $1, %ebp
    and     %al, %bpl
    xor     %eax, %eax
    lea     1(%rax), %edx
    test    %ebp, %ebp
    cmovz   %rdx, %r8
    cmovz   %rax, %r9
    cmovz   %rax, %r10
    cmovz   %rax, %r11
    STORE_LIMBS %rsp, S_K
    lea     S_R(%rsp), %rdx
    lea     S_K(%rsp), %rsi
    lea     S_G(%rsp), %rdi
    call    crypto_secp256k1_point_mul
    lea     S_R(%rsp), %rdi
    lea     S_XY(%rsp), %rsi
    call    crypto_secp256k1_point_affine
    LOAD_LIMBS %rsp, S_XY                   /* r = x mod n */
    REDUCE_N %r15
    mov     %r8, %rcx
    or      %r9, %rcx
    or      %r10, %rcx
    or      %r11, %rcx
    setnz   %al
    and     %al, %bpl
    STORE_LIMBS %rsp, S_RR
    FMUL    S_T1, S_RR, S_R2                /* s = k^-1 (z + r d) mod n, Montgomery form */
    FMUL    S_T2, S_D, S_R2
    FMUL    S_T3, S_T1, S_T2
    FMUL    S_T2, S_Z, S_R2
    FADD    S_S, S_T3, S_T2
    FMUL    S_T2, S_K, S_R2
    lea     S_T2(%rsp), %rdi
    lea     327f(%rip), %rsi
    mov     %r15, %rdx
    lea     S_T3(%rsp), %rcx
    call    crypto_secp256k1_mod_pow
    FMUL    S_T1, S_T3, S_S
    FMUL    S_S, S_T1, S_ONE
    LOAD_LIMBS %rsp, S_S
    STORE_LIMBS %rsp, S_XY+32
    mov     %r8, %rcx
    or      %r9, %rcx
    or      %r10, %rcx
    or      %r11, %rcx
    setnz   %al
    and     %al, %bpl
    mov     %r12d, %eax
    xor     $1, %eax
    and     %eax, %ebp                      /* take = usable AND NOT selected */
    or      %ebp, %r12d
    xor     %ecx, %ecx
4:  mov     S_PICK(%rsp,%rcx), %rax
    mov     S_XY(%rsp,%rcx), %rdx
    test    %ebp, %ebp
    cmovnz  %rdx, %rax
    mov     %rax, S_PICK(%rsp,%rcx)
    add     $8, %ecx
    cmp     $64, %ecx
    jne     4b
    xor     %ebx, %ebx                      /* advance even on the last draw */
    mov     $33, %edx
    jmp     3b

5:  mov     $CRYPTO_SECP256K1_NO_NONCE, %eax
    test    %r12d, %r12d
    jz      9f
    LOAD_LIMBS %rsp, S_PICK
    BELOW   %r15
    mov     $CRYPTO_SECP256K1_UNRECOVERABLE_NONCE, %eax
    jae     9f
    STORE_BE %r14, 0
    LOAD_LIMBS %rsp, S_PICK+32
    mov     (%r15), %rax
    sub     %r8, %rax
    mov     8(%r15), %rdx
    sbb     %r9, %rdx
    mov     16(%r15), %rcx
    sbb     %r10, %rcx
    mov     24(%r15), %rsi
    sbb     %r11, %rsi
    /* Select min(s, n-s) without branching on s. */
    cmp     %r8, %rax
    mov     %rdx, %rdi
    sbb     %r9, %rdi
    mov     %rcx, %rdi
    sbb     %r10, %rdi
    mov     %rsi, %rdi
    sbb     %r11, %rdi
    cmovb   %rax, %r8
    cmovb   %rdx, %r9
    cmovb   %rcx, %r10
    cmovb   %rsi, %r11
    STORE_BE %r14, 32
    xor     %eax, %eax
9:  LEAVE   S_FRAME
END_FUNCTION crypto_secp256k1_sign
    .fill 56, 1, 0x90        /* Preserve downstream entry points and relative calls. */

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
.set V_FRAME, 840

/*
 * crypto_secp256k1_verify(public_key, hash, signature, valid) -> status
 * r12 public_key, r13 hash, r14 signature, rbx valid, rbp the result,
 * r15 n record. Valid when 1 <= r, s < n, s <= (n - 1) / 2 and
 * x(u1 G + u2 Q) mod n = r, with u1 = z / s and u2 = r / s.
 */
FUNCTION crypto_secp256k1_verify
    ENTER   V_FRAME
    mov     %rdi, %r12
    mov     %rsi, %r13
    mov     %rdx, %r14
    mov     %rcx, %rbx
    lea     321f(%rip), %r15
    lea     V_P(%rsp), %rsi
    mov     %r12, %rdi
    call    crypto_secp256k1_lift_x
    test    %rax, %rax
    jnz     9f
    xor     %ebp, %ebp
    LOAD_BE %r14, 0
    IF_ZERO 7f
    BELOW   %r15
    jae     7f
    STORE_LIMBS %rsp, V_RR
    LOAD_BE %r14, 32
    IF_ZERO 7f
    lea     328f(%rip), %rdx
    mov     (%rdx), %rax
    sub     %r8, %rax
    mov     8(%rdx), %rax
    sbb     %r9, %rax
    mov     16(%rdx), %rax
    sbb     %r10, %rax
    mov     24(%rdx), %rax
    sbb     %r11, %rax
    jb      7f
    STORE_LIMBS %rsp, V_S
    LOAD_BE %r13
    REDUCE_N %r15
    STORE_LIMBS %rsp, V_Z
    SET_ONE V_ONE
    COPY    %rsp, V_R2, %r15, CRYPTO_SECP256K1_MOD_R2
    LOAD_G  V_G
    FMUL    V_T, V_S, V_R2
    lea     V_T(%rsp), %rdi
    lea     327f(%rip), %rsi
    mov     %r15, %rdx
    lea     V_W(%rsp), %rcx
    call    crypto_secp256k1_mod_pow
    FMUL    V_T, V_Z, V_R2
    FMUL    V_S, V_T, V_W
    FMUL    V_U1, V_S, V_ONE
    FMUL    V_T, V_RR, V_R2
    FMUL    V_S, V_T, V_W
    FMUL    V_U2, V_S, V_ONE
    lea     V_A(%rsp), %rdx
    lea     V_U1(%rsp), %rsi
    lea     V_G(%rsp), %rdi
    call    crypto_secp256k1_point_mul
    lea     V_B(%rsp), %rdx
    lea     V_U2(%rsp), %rsi
    lea     V_P(%rsp), %rdi
    call    crypto_secp256k1_point_mul
    lea     V_A(%rsp), %rdi
    lea     V_B(%rsp), %rsi
    lea     V_C(%rsp), %rdx
    call    crypto_secp256k1_point_add
    lea     V_C(%rsp), %rdi
    lea     V_XY(%rsp), %rsi
    call    crypto_secp256k1_point_affine
    LOAD_LIMBS %rsp, V_XY
    REDUCE_N %r15
    xor     V_RR(%rsp), %r8
    xor     V_RR+8(%rsp), %r9
    xor     V_RR+16(%rsp), %r10
    xor     V_RR+24(%rsp), %r11
    or      %r9, %r8
    or      %r11, %r10
    or      %r10, %r8
    sete    %bpl
7:  mov     %rbp, (%rbx)
    mov     $CRYPTO_OK, %eax
9:  LEAVE   V_FRAME
END_FUNCTION crypto_secp256k1_verify

/* ---------------------------------------------------------------- Points */

.set L_X, 0
.set L_RHS, 32
.set L_Y, 64
.set L_T, 96
.set L_ONE, 128
.set L_ZERO, 160
.set L_FRAME, 200

/*
 * crypto_secp256k1_lift_x(public_key, point) -> status: the point of a
 * compressed public key (SEC 1 section 2.3.4), with Z = 1. rbx point,
 * rbp public_key, r12 prefix byte, r15 p record.
 */
LOCAL_FUNCTION crypto_secp256k1_lift_x
    ENTER   L_FRAME
    mov     %rsi, %rbx
    mov     %rdi, %rbp
    lea     320f(%rip), %r15
    mov     $CRYPTO_INVALID_PUBLIC_KEY, %eax
    movzbl  (%rbp), %r12d
    lea     -2(%r12), %ecx
    cmp     $1, %ecx
    ja      9f
    LOAD_BE %rbp, 1
    BELOW   %r15
    mov     $CRYPTO_INVALID_PUBLIC_KEY, %eax
    jae     9f
    STORE_LIMBS %rsp, L_X
    lea     L_X(%rsp), %rdi
    lea     CRYPTO_SECP256K1_MOD_R2(%r15), %rsi
    mov     %r15, %rdx
    mov     %rbx, %rcx                      /* X = x in Montgomery form */
    call    crypto_secp256k1_mod_mul
    mov     %rbx, %rdi
    mov     %rbx, %rsi
    mov     %r15, %rdx
    lea     L_RHS(%rsp), %rcx               /* x^3 + 7 */
    call    crypto_secp256k1_mod_mul
    lea     L_RHS(%rsp), %rdi
    mov     %rbx, %rsi
    mov     %r15, %rdx
    lea     L_T(%rsp), %rcx
    call    crypto_secp256k1_mod_mul
    lea     L_T(%rsp), %rdi
    lea     324f(%rip), %rsi
    mov     %r15, %rdx
    lea     L_RHS(%rsp), %rcx
    call    crypto_secp256k1_mod_add
    lea     L_RHS(%rsp), %rdi
    lea     326f(%rip), %rsi
    mov     %r15, %rdx
    lea     L_Y(%rsp), %rcx                 /* y = (x^3 + 7)^((p + 1) / 4) */
    call    crypto_secp256k1_mod_pow
    FMUL    L_T, L_Y, L_Y
    LOAD_LIMBS %rsp, L_T
    xor     L_RHS(%rsp), %r8
    xor     L_RHS+8(%rsp), %r9
    xor     L_RHS+16(%rsp), %r10
    xor     L_RHS+24(%rsp), %r11
    or      %r9, %r8
    or      %r11, %r10
    or      %r10, %r8
    mov     $CRYPTO_INVALID_PUBLIC_KEY, %eax
    jnz     9f                              /* no square root: x is not on the curve */
    SET_ONE L_ONE
    FMUL    L_T, L_Y, L_ONE
    COPY    %rbx, 32, %rsp, L_Y
    mov     L_T(%rsp), %rax
    xor     %r12, %rax
    test    $1, %al
    jz      3f
    SET_ZERO L_ZERO                         /* the other root, p - y */
    lea     L_ZERO(%rsp), %rdi
    lea     L_Y(%rsp), %rsi
    mov     %r15, %rdx
    lea     32(%rbx), %rcx
    call    crypto_secp256k1_mod_sub
3:  COPY    %rbx, 64, %r15, CRYPTO_SECP256K1_MOD_ONE
    mov     $CRYPTO_OK, %eax
9:  LEAVE   L_FRAME
END_FUNCTION crypto_secp256k1_lift_x

.set M_R, 0
.set M_T, 96
.set M_P, 192
.set M_FRAME, 296

/*
 * crypto_secp256k1_point_mul(base, scalar, point) -> status: point = scalar * base.
 * scalar: 4 limbs. For each bit from 255 down: T = 2R, R = T + base, and R
 * takes T where the bit is 0, through a mask. rbx point, rbp scalar, r12 bit.
 */
LOCAL_FUNCTION crypto_secp256k1_point_mul
    ENTER   M_FRAME
    mov     %rdx, %rbx
    mov     %rsi, %rbp
    lea     320f(%rip), %r15
    COPY    %rsp, M_P, %rdi, 0
    COPY    %rsp, M_P+32, %rdi, 32
    COPY    %rsp, M_P+64, %rdi, 64
    SET_ZERO M_R                            /* R = (0 : 1 : 0), the point at infinity */
    COPY    %rsp, M_R+32, %r15, CRYPTO_SECP256K1_MOD_ONE
    SET_ZERO M_R+64
    mov     $255, %r12d
1:  lea     M_R(%rsp), %rdi
    lea     M_T(%rsp), %rsi
    call    crypto_secp256k1_point_double
    lea     M_T(%rsp), %rdi
    lea     (M_P-M_T)(%rdi), %rsi
    lea     M_R(%rsp), %rdx
    call    crypto_secp256k1_point_add
    mov     %r12, %rax
    shr     $6, %rax
    mov     (%rbp,%rax,8), %rax
    mov     %r12d, %ecx
    shr     %cl, %rax
    and     $1, %eax
    dec     %rax
    xor     %ecx, %ecx
2:  mov     (%rsp,%rcx,8), %rdx
    mov     M_T(%rsp,%rcx,8), %rsi
    xor     %rdx, %rsi
    and     %rax, %rsi
    xor     %rsi, %rdx
    mov     %rdx, (%rsp,%rcx,8)
    inc     %ecx
    cmp     $12, %ecx
    jb      2b
    dec     %r12
    jns     1b
    COPY    %rbx, 0, %rsp, M_R
    COPY    %rbx, 32, %rsp, M_R+32
    COPY    %rbx, 64, %rsp, M_R+64
    xor     %eax, %eax
    LEAVE   M_FRAME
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
.set A_FRAME, 456

/*
 * crypto_secp256k1_point_add(first, second, point) -> status: point = first + second,
 * Renes-Costello-Batina algorithm 7 with a = 0 and b3 = 21. The result is
 * disjoint from both inputs. rbx point, r14 b3, r15 p record.
 */
LOCAL_FUNCTION crypto_secp256k1_point_add
    ENTER   A_FRAME
    mov     %rdx, %rbx
    lea     320f(%rip), %r15
    lea     323f(%rip), %r14
    COPY    %rsp, A_X1, %rdi, 0, %rcx
    COPY    %rsp, A_Y1, %rdi, 32, %rcx
    COPY    %rsp, A_Z1, %rdi, 64, %rcx
    COPY    %rsp, A_X2, %rsi, 0, %rcx
    COPY    %rsp, A_Y2, %rsi, 32, %rcx
    COPY    %rsp, A_Z2, %rsi, 64, %rcx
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
    COPY    %rbx, 0, %rsp, A_T0, %rcx
    COPY    %rbx, 32, %rsp, A_T1, %rcx
    COPY    %rbx, 64, %rsp, A_T2, %rcx
    LEAVE   A_FRAME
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
.set D_FRAME, 296

/*
 * crypto_secp256k1_point_double(base, point) -> status: point = 2 * base,
 * Renes-Costello-Batina algorithm 9 with a = 0 and b3 = 21. The output is disjoint from base.
 * rbx point, r14 b3, r15 p record.
 */
LOCAL_FUNCTION crypto_secp256k1_point_double
    ENTER   D_FRAME
    mov     %rsi, %rbx
    lea     320f(%rip), %r15
    lea     323f(%rip), %r14
    COPY    %rsp, D_X, %rdi, 0, %rcx
    COPY    %rsp, D_Y, %rdi, 32, %rcx
    COPY    %rsp, D_Z, %rdi, 64, %rcx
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
    COPY    %rbx, 0, %rsp, D_X3, %rcx
    COPY    %rbx, 32, %rsp, D_Y3, %rcx
    COPY    %rbx, 64, %rsp, D_Z3, %rcx
    LEAVE   D_FRAME
END_FUNCTION crypto_secp256k1_point_double

/*
 * crypto_secp256k1_point_affine(point, xy) -> status: x = X / Z and y = Y / Z as plain
 * limbs at xy and xy + 32. The point at infinity gives 0, 0.
 * rbx xy, rbp point, r15 p record. 1 / Z at rsp, 1 at rsp + 32, decoded inverse at rsp + 64.
 */
LOCAL_FUNCTION crypto_secp256k1_point_affine
    ENTER   96, 1
    mov     %rsi, %rbx
    mov     %rdi, %rbp
    lea     320f(%rip), %r15
    SET_ONE 32
    lea     64(%rbp), %rdi
    lea     325f(%rip), %rsi
    mov     %r15, %rdx
    mov     %rsp, %rcx
    call    crypto_secp256k1_mod_pow
    mov     %rsp, %rdi
    lea     32(%rsp), %rsi
    mov     %r15, %rdx
    lea     64(%rsp), %rcx
    call    crypto_secp256k1_mod_mul
    mov     %rbp, %rdi
    lea     64(%rsp), %rsi
    mov     %r15, %rdx
    mov     %rbx, %rcx
    call    crypto_secp256k1_mod_mul
    lea     32(%rbp), %rdi
    lea     64(%rsp), %rsi
    mov     %r15, %rdx
    lea     32(%rbx), %rcx
    call    crypto_secp256k1_mod_mul
    LEAVE   96, 1
END_FUNCTION crypto_secp256k1_point_affine

/* ---------------------------------------------------------------- Modular arithmetic */

/*
 * crypto_secp256k1_mod_pow(base, exponent, modulus, result) -> 0: base^exponent
 * in Montgomery form, by squaring and multiplying from bit 255 down. The
 * exponent is public. rbx result, rbp exponent, r12 modulus, r13 bit.
 * base at rsp, running value at rsp + 32, square at rsp + 64.
 */
LOCAL_FUNCTION crypto_secp256k1_mod_pow
    ENTER   104
    mov     %rcx, %rbx
    mov     %rsi, %rbp
    mov     %rdx, %r12
    COPY    %rsp, 0, %rdi, 0
    COPY    %rsp, 32, %r12, CRYPTO_SECP256K1_MOD_ONE
    mov     $255, %r13d
1:  lea     32(%rsp), %rdi
    lea     32(%rsp), %rsi
    mov     %r12, %rdx
    lea     64(%rsp), %rcx
    call    crypto_secp256k1_mod_mul
    COPY    %rsp, 32, %rsp, 64
    mov     %r13, %rax
    shr     $6, %rax
    mov     (%rbp,%rax,8), %rax
    mov     %r13d, %ecx
    shr     %cl, %rax
    test    $1, %al
    jz      2f
    lea     64(%rsp), %rdi
    mov     %rsp, %rsi
    mov     %r12, %rdx
    lea     32(%rsp), %rcx
    call    crypto_secp256k1_mod_mul
2:  dec     %r13
    jns     1b
    COPY    %rbx, 0, %rsp, 32
    xor     %eax, %eax
    LEAVE   104
END_FUNCTION crypto_secp256k1_mod_pow

/*
 * crypto_secp256k1_mod_mul(a, b, modulus, result) -> 0: a * b / 2^256 mod m, for
 * a, b < m (CIOS). result may be a or b.
 * rbx b, T r8 to r13, b_i r14, q r15, rbp the carry limb.
 */
LOCAL_FUNCTION crypto_secp256k1_mod_mul
    push    %rbx
    UNWIND_PUSH %rbx
    push    %rbp
    UNWIND_PUSH %rbp
    push    %r12
    UNWIND_PUSH %r12
    push    %r13
    UNWIND_PUSH %r13
    push    %r14
    UNWIND_PUSH %r14
    push    %r15
    UNWIND_PUSH %r15
    UNWIND_END_PROLOGUE
    mov     %rdi, %rax
    mov     %rcx, %rdi
    mov     %rdx, %rcx
    mov     %rsi, %rdx
    mov     %rax, %rsi
    mov     %rdx, %rbx
    xor     %r8d, %r8d
    xor     %r9d, %r9d
    xor     %r10d, %r10d
    xor     %r11d, %r11d
    xor     %r12d, %r12d
    .irp off, 0, 8, 16, 24
    xor     %r13d, %r13d
    mov     \off(%rbx), %r14                /* T += a * b_i */
    mov     (%rsi), %rax
    mul     %r14
    add     %rax, %r8
    adc     $0, %rdx
    mov     %rdx, %rbp
    mov     8(%rsi), %rax
    mul     %r14
    add     %rbp, %rax
    adc     $0, %rdx
    add     %rax, %r9
    adc     $0, %rdx
    mov     %rdx, %rbp
    mov     16(%rsi), %rax
    mul     %r14
    add     %rbp, %rax
    adc     $0, %rdx
    add     %rax, %r10
    adc     $0, %rdx
    mov     %rdx, %rbp
    mov     24(%rsi), %rax
    mul     %r14
    add     %rbp, %rax
    adc     $0, %rdx
    add     %rax, %r11
    adc     $0, %rdx
    add     %rdx, %r12
    adc     $0, %r13
    mov     %r8, %r15                       /* q = T0 * -m^-1 mod 2^64 */
    imul    CRYPTO_SECP256K1_MOD_INVERSE(%rcx), %r15
    mov     (%rcx), %rax                    /* T = (T + q * m) / 2^64 */
    mul     %r15
    add     %rax, %r8
    adc     $0, %rdx
    mov     %rdx, %rbp
    mov     8(%rcx), %rax
    mul     %r15
    add     %rbp, %rax
    adc     $0, %rdx
    add     %rax, %r9
    adc     $0, %rdx
    mov     %rdx, %rbp
    mov     16(%rcx), %rax
    mul     %r15
    add     %rbp, %rax
    adc     $0, %rdx
    add     %rax, %r10
    adc     $0, %rdx
    mov     %rdx, %rbp
    mov     24(%rcx), %rax
    mul     %r15
    add     %rbp, %rax
    adc     $0, %rdx
    add     %rax, %r11
    adc     $0, %rdx
    add     %rdx, %r12
    adc     $0, %r13
    mov     %r9, %r8
    mov     %r10, %r9
    mov     %r11, %r10
    mov     %r12, %r11
    mov     %r13, %r12
    .endr
    mov     %r8, %rax                       /* T - m when T >= m */
    sub     (%rcx), %rax
    mov     %r9, %rdx
    sbb     8(%rcx), %rdx
    mov     %r10, %r14
    sbb     16(%rcx), %r14
    mov     %r11, %r15
    sbb     24(%rcx), %r15
    sbb     $0, %r12
    cmovnc  %rax, %r8
    cmovnc  %rdx, %r9
    cmovnc  %r14, %r10
    cmovnc  %r15, %r11
    mov     %r8, (%rdi)
    mov     %r9, 8(%rdi)
    mov     %r10, 16(%rdi)
    mov     %r11, 24(%rdi)
    xor     %eax, %eax
    UNWIND_BEGIN_EPILOGUE
    pop     %r15
    UNWIND_POP %r15
    pop     %r14
    UNWIND_POP %r14
    pop     %r13
    UNWIND_POP %r13
    pop     %r12
    UNWIND_POP %r12
    pop     %rbp
    UNWIND_POP %rbp
    pop     %rbx
    UNWIND_POP %rbx
    UNWIND_END_EPILOGUE
    ret
END_FUNCTION crypto_secp256k1_mod_mul

/* crypto_secp256k1_mod_add(a, b, modulus, result) -> 0: a + b mod m, for a, b < m. */
LOCAL_FUNCTION crypto_secp256k1_mod_add
    UNWIND_END_PROLOGUE
    mov     (%rdi), %r8
    mov     8(%rdi), %r9
    mov     16(%rdi), %r10
    mov     24(%rdi), %r11
    add     (%rsi), %r8
    adc     8(%rsi), %r9
    adc     16(%rsi), %r10
    adc     24(%rsi), %r11
    mov     $0, %eax
    adc     $0, %rax
    mov     %r8, (%rcx)                     /* the sum, then the sum - m when that does not borrow */
    mov     %r9, 8(%rcx)
    mov     %r10, 16(%rcx)
    mov     %r11, 24(%rcx)
    sub     (%rdx), %r8
    sbb     8(%rdx), %r9
    sbb     16(%rdx), %r10
    sbb     24(%rdx), %r11
    sbb     $0, %rax
    cmovc   (%rcx), %r8
    cmovc   8(%rcx), %r9
    cmovc   16(%rcx), %r10
    cmovc   24(%rcx), %r11
    mov     %r8, (%rcx)
    mov     %r9, 8(%rcx)
    mov     %r10, 16(%rcx)
    mov     %r11, 24(%rcx)
    xor     %eax, %eax
    ret
END_FUNCTION crypto_secp256k1_mod_add

/* crypto_secp256k1_mod_sub(a, b, modulus, result) -> 0: a - b mod m, for a, b < m. */
LOCAL_FUNCTION crypto_secp256k1_mod_sub
    UNWIND_END_PROLOGUE
    mov     (%rdi), %r8
    mov     8(%rdi), %r9
    mov     16(%rdi), %r10
    mov     24(%rdi), %r11
    sub     (%rsi), %r8
    sbb     8(%rsi), %r9
    sbb     16(%rsi), %r10
    sbb     24(%rsi), %r11
    sbb     %rax, %rax                      /* all ones on a borrow */
    mov     %r8, (%rcx)                     /* the difference, then the difference + m on a borrow */
    mov     %r9, 8(%rcx)
    mov     %r10, 16(%rcx)
    mov     %r11, 24(%rcx)
    add     (%rdx), %r8
    adc     8(%rdx), %r9
    adc     16(%rdx), %r10
    adc     24(%rdx), %r11
    test    %rax, %rax
    cmovz   (%rcx), %r8
    cmovz   8(%rcx), %r9
    cmovz   16(%rcx), %r10
    cmovz   24(%rcx), %r11
    mov     %r8, (%rcx)
    mov     %r9, 8(%rcx)
    mov     %r10, 16(%rcx)
    mov     %r11, 24(%rcx)
    xor     %eax, %eax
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
