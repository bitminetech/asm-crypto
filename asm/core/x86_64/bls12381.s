/*
 * BLS12-381 for x86-64 (System V AMD64 psABI): the field tower, the groups
 * G1 and G2, the optimal ate pairing, hash to G2 (RFC 9380) and the BLS
 * signatures of the proof of possession scheme, then the KZG commitments of
 * blobs and cells over it, as cryptography-specs v0.3.0 defines them
 * (EthLib/Cryptography/Bls and Kzg). AT&T syntax. Baseline x86-64
 * instructions only.
 * Requirements: docs/reference/bls12-381.md, docs/reference/hash-to-curve.md,
 * docs/reference/bls-signatures.md, docs/reference/kzg.md,
 * docs/reference/kzg-cells.md. Layouts: include/bls12381.inc,
 * include/kzg.inc.
 *
 * The functions and their steps follow the ARM64 file one for one. The
 * pointers that ARM64 keeps in x19 to x24 are in rbx, rbp, r12, r13, r14
 * and r15.
 *
 * Every macro has a named parameter. In a macro without one, the Mach-O
 * assembler reads $0 to $9 as positional arguments.
 */
.set ISA_X86_64, 1
.include "crypto.inc"
.include "bls12381.inc"
.include "kzg.inc"
.include "platform.inc"

/*
 * Frame: rbx, rbp, r12-r15, then bytes of locals at rsp. bytes is 8 more
 * than a multiple of 16, so rsp is 16-byte aligned at each call.
 */
.macro ENTER bytes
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
    sub     $\bytes, %rsp
    UNWIND_ALLOC \bytes
    UNWIND_END_PROLOGUE
.endm

.macro LEAVE bytes
    UNWIND_BEGIN_EPILOGUE
    add     $\bytes, %rsp
    UNWIND_FREE \bytes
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
.endm

/* ---------------------------------------------------------------- Macros */

/* rdi = oa(ra), rsi = ob(rb), rdx = oc(rc); then call fn. */
.macro C3 fn, ra, oa, rb, ob, rc, oc
    lea     \oa(\ra), %rdi
    lea     \ob(\rb), %rsi
    lea     \oc(\rc), %rdx
    call    \fn
.endm

.macro C2 fn, ra, oa, rb, ob
    lea     \oa(\ra), %rdi
    lea     \ob(\rb), %rsi
    call    \fn
.endm

/* The same with a global function of this library. */
.macro G3 fn, ra, oa, rb, ob, rc, oc
    lea     \oa(\ra), %rdi
    lea     \ob(\rb), %rsi
    lea     \oc(\rc), %rdx
    CALL_GLOBAL \fn
.endm

.macro G2 fn, ra, oa, rb, ob
    lea     \oa(\ra), %rdi
    lea     \ob(\rb), %rsi
    CALL_GLOBAL \fn
.endm

.macro FMUL ra, oa, rb, ob, rc, oc
    C3      crypto_bls_fp_mul, \ra, \oa, \rb, \ob, \rc, \oc
.endm
.macro FADD ra, oa, rb, ob, rc, oc
    C3      crypto_bls_fp_add, \ra, \oa, \rb, \ob, \rc, \oc
.endm
.macro FSUB ra, oa, rb, ob, rc, oc
    C3      crypto_bls_fp_sub, \ra, \oa, \rb, \ob, \rc, \oc
.endm

/*
 * The .rept bodies below take no immediates: a .rept body has no named
 * parameter, so the Mach-O assembler would read $0 to $9 in it.
 */

/* Copy n bytes in words, advancing rcx and rdx past the source and destination. */
.macro COPY_WORDS n, word
    .rept   (\n) / 8
    mov     (%rcx), \word
    mov     \word, (%rdx)
    lea     8(%rcx), %rcx
    lea     8(%rdx), %rdx
    .endr
.endm

/* Copy n bytes (a multiple of 8) from os(rs) to od(rd). Uses the selected word register, rcx, rdx. */
.macro COPY rd, od, rs, os, n, word=%rax
    lea     \os(\rs), %rcx
    lea     \od(\rd), %rdx
    COPY_WORDS \n, \word
.endm

/* Zero n bytes (a multiple of 8) at od(rd). Uses rax, rcx. */
.macro ZERO rd, od, n
    lea     \od(\rd), %rcx
    xor     %eax, %eax
    .rept   (\n) / 8
    mov     %rax, (%rcx)
    lea     8(%rcx), %rcx
    .endr
.endm

/* ZF set when the n bytes (a multiple of 8) at os(rs) are all zero. Uses rax, rcx. */
.macro IS_ZERO rs, os, n
    lea     \os(\rs), %rcx
    xor     %eax, %eax
    .rept   (\n) / 8
    or      (%rcx), %rax
    lea     8(%rcx), %rcx
    .endr
    test    %rax, %rax
.endm

/* ZF set when the n bytes (a multiple of 8) at oa(ra) equal those at ob(rb). Uses rax, rcx, rdx, r8. */
.macro EQUAL ra, oa, rb, ob, n
    lea     \oa(\ra), %rcx
    lea     \ob(\rb), %rdx
    xor     %eax, %eax
    .rept   (\n) / 8
    mov     (%rcx), %r8
    xor     (%rdx), %r8
    or      %r8, %rax
    lea     8(%rcx), %rcx
    lea     8(%rdx), %rdx
    .endr
    test    %rax, %rax
.endm

/* The Fp element 1 (Montgomery form) at od(rd). Uses rax, rcx, rdx. */
.macro SET_ONE rd, od
    lea     900f+BLS_FP_RECORD_ONE(%rip), %rcx
    lea     \od(\rd), %rdx
    .irp i, 0, 8, 16, 24, 32, 40
    mov     \i(%rcx), %rax
    mov     %rax, \i(%rdx)
    .endr
.endm

/* ---------------------------------------------------------------- Fp */

/*
 * crypto_bls_fp_mul(result, a, b): a * b / 2^384 mod p, for a, b < p (CIOS).
 * result may be a or b. rsi a, rbx b, T r8 to r15, b_i and q rcx, rbp the
 * carry limb; the limbs of p are read from the record; result is kept on
 * the stack.
 */
LOCAL_FUNCTION crypto_bls_fp_mul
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
    push    %rdi
    UNWIND_PUSH %rdi
    UNWIND_END_PROLOGUE
    mov     %rdx, %rbx
    xor     %r8d, %r8d
    xor     %r9d, %r9d
    xor     %r10d, %r10d
    xor     %r11d, %r11d
    xor     %r12d, %r12d
    xor     %r13d, %r13d
    xor     %r14d, %r14d
.ifdef CRYPTO_ADX
    .irp off, 0, 8, 16, 24, 32, 40          /* the x variant: mulx, and the carry chains of adcx and adox */
    mov     \off(%rbx), %rdx                /* T += a * b_i */
    xor     %r15d, %r15d                    /* CF and OF clear */
    mulx    (%rsi), %rax, %rbp
    adcx    %rax, %r8
    adox    %rbp, %r9
    mulx    8(%rsi), %rax, %rbp
    adcx    %rax, %r9
    adox    %rbp, %r10
    mulx    16(%rsi), %rax, %rbp
    adcx    %rax, %r10
    adox    %rbp, %r11
    mulx    24(%rsi), %rax, %rbp
    adcx    %rax, %r11
    adox    %rbp, %r12
    mulx    32(%rsi), %rax, %rbp
    adcx    %rax, %r12
    adox    %rbp, %r13
    mulx    40(%rsi), %rax, %rbp
    adcx    %rax, %r13
    adox    %rbp, %r14
    mov     $0, %eax
    adcx    %rax, %r14
    adox    %rax, %r15
    adcx    %rax, %r15
    mov     %r8, %rdx                       /* q = T0 * -p^-1 mod 2^64 */
    imul    900f+BLS_FP_RECORD_INVERSE(%rip), %rdx
    xor     %eax, %eax                      /* T = (T + q * p) / 2^64 */
    mulx    900f(%rip), %rax, %rbp
    adcx    %rax, %r8
    adox    %rbp, %r9
    mulx    900f+8(%rip), %rax, %rbp
    adcx    %rax, %r9
    adox    %rbp, %r10
    mulx    900f+16(%rip), %rax, %rbp
    adcx    %rax, %r10
    adox    %rbp, %r11
    mulx    900f+24(%rip), %rax, %rbp
    adcx    %rax, %r11
    adox    %rbp, %r12
    mulx    900f+32(%rip), %rax, %rbp
    adcx    %rax, %r12
    adox    %rbp, %r13
    mulx    900f+40(%rip), %rax, %rbp
    adcx    %rax, %r13
    adox    %rbp, %r14
    mov     $0, %eax
    adcx    %rax, %r14
    adox    %rax, %r15
    adcx    %rax, %r15
    mov     %r9, %r8
    mov     %r10, %r9
    mov     %r11, %r10
    mov     %r12, %r11
    mov     %r13, %r12
    mov     %r14, %r13
    mov     %r15, %r14
    .endr
.else
    .irp off, 0, 8, 16, 24, 32, 40
    xor     %r15d, %r15d
    mov     \off(%rbx), %rcx                /* T += a * b_i */
    mov     (%rsi), %rax
    mul     %rcx
    add     %rax, %r8
    adc     $0, %rdx
    mov     %rdx, %rbp
    mov     8(%rsi), %rax
    mul     %rcx
    add     %rbp, %rax
    adc     $0, %rdx
    add     %rax, %r9
    adc     $0, %rdx
    mov     %rdx, %rbp
    mov     16(%rsi), %rax
    mul     %rcx
    add     %rbp, %rax
    adc     $0, %rdx
    add     %rax, %r10
    adc     $0, %rdx
    mov     %rdx, %rbp
    mov     24(%rsi), %rax
    mul     %rcx
    add     %rbp, %rax
    adc     $0, %rdx
    add     %rax, %r11
    adc     $0, %rdx
    mov     %rdx, %rbp
    mov     32(%rsi), %rax
    mul     %rcx
    add     %rbp, %rax
    adc     $0, %rdx
    add     %rax, %r12
    adc     $0, %rdx
    mov     %rdx, %rbp
    mov     40(%rsi), %rax
    mul     %rcx
    add     %rbp, %rax
    adc     $0, %rdx
    add     %rax, %r13
    adc     $0, %rdx
    add     %rdx, %r14
    adc     $0, %r15
    mov     %r8, %rcx                       /* q = T0 * -p^-1 mod 2^64 */
    imul    900f+BLS_FP_RECORD_INVERSE(%rip), %rcx
    mov     900f(%rip), %rax                /* T = (T + q * p) / 2^64 */
    mul     %rcx
    add     %rax, %r8
    adc     $0, %rdx
    mov     %rdx, %rbp
    mov     900f+8(%rip), %rax
    mul     %rcx
    add     %rbp, %rax
    adc     $0, %rdx
    add     %r9, %rax
    adc     $0, %rdx
    mov     %rax, %r8
    mov     %rdx, %rbp
    mov     900f+16(%rip), %rax
    mul     %rcx
    add     %rbp, %rax
    adc     $0, %rdx
    add     %r10, %rax
    adc     $0, %rdx
    mov     %rax, %r9
    mov     %rdx, %rbp
    mov     900f+24(%rip), %rax
    mul     %rcx
    add     %rbp, %rax
    adc     $0, %rdx
    add     %r11, %rax
    adc     $0, %rdx
    mov     %rax, %r10
    mov     %rdx, %rbp
    mov     900f+32(%rip), %rax
    mul     %rcx
    add     %rbp, %rax
    adc     $0, %rdx
    add     %r12, %rax
    adc     $0, %rdx
    mov     %rax, %r11
    mov     %rdx, %rbp
    mov     900f+40(%rip), %rax
    mul     %rcx
    add     %rbp, %rax
    adc     $0, %rdx
    add     %r13, %rax
    adc     $0, %rdx
    mov     %rax, %r12
    mov     %r14, %r13
    add     %rdx, %r13
    adc     $0, %r15
    mov     %r15, %r14
    .endr
.endif
    mov     %r8, %rax                       /* T - p when T >= p */
    sub     900f(%rip), %rax
    mov     %r9, %rcx
    sbb     900f+8(%rip), %rcx
    mov     %r10, %rdx
    sbb     900f+16(%rip), %rdx
    mov     %r11, %rsi
    sbb     900f+24(%rip), %rsi
    mov     %r12, %rbx
    sbb     900f+32(%rip), %rbx
    mov     %r13, %rbp
    sbb     900f+40(%rip), %rbp
    sbb     $0, %r14
    cmovae  %rax, %r8
    cmovae  %rcx, %r9
    cmovae  %rdx, %r10
    cmovae  %rsi, %r11
    cmovae  %rbx, %r12
    cmovae  %rbp, %r13
    mov     (%rsp), %rdi                    /* result */
    mov     %r8, (%rdi)
    mov     %r9, 8(%rdi)
    mov     %r10, 16(%rdi)
    mov     %r11, 24(%rdi)
    mov     %r12, 32(%rdi)
    mov     %r13, 40(%rdi)
    UNWIND_BEGIN_EPILOGUE
    pop     %rdi
    UNWIND_POP %rdi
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
END_FUNCTION crypto_bls_fp_mul

/* crypto_bls_fp_add(result, a, b): a + b mod p, for a, b < p. result may be a or b. */
LOCAL_FUNCTION crypto_bls_fp_add
    UNWIND_END_PROLOGUE
    mov     (%rsi), %rax
    mov     8(%rsi), %rcx
    mov     16(%rsi), %r8
    mov     24(%rsi), %r9
    mov     32(%rsi), %r10
    mov     40(%rsi), %r11
    add     (%rdx), %rax
    adc     8(%rdx), %rcx
    adc     16(%rdx), %r8
    adc     24(%rdx), %r9
    adc     32(%rdx), %r10
    adc     40(%rdx), %r11
    sbb     %rsi, %rsi                      /* -1 on a carry out */
    mov     %rax, (%rdi)                    /* the sum, then the sum - p when it is p or more */
    mov     %rcx, 8(%rdi)
    mov     %r8, 16(%rdi)
    mov     %r9, 24(%rdi)
    mov     %r10, 32(%rdi)
    mov     %r11, 40(%rdi)
    sub     900f(%rip), %rax
    sbb     900f+8(%rip), %rcx
    sbb     900f+16(%rip), %r8
    sbb     900f+24(%rip), %r9
    sbb     900f+32(%rip), %r10
    sbb     900f+40(%rip), %r11
    sbb     $0, %rsi                        /* borrow when sum < p and no carry out */
    cmovc   (%rdi), %rax
    cmovc   8(%rdi), %rcx
    cmovc   16(%rdi), %r8
    cmovc   24(%rdi), %r9
    cmovc   32(%rdi), %r10
    cmovc   40(%rdi), %r11
    mov     %rax, (%rdi)
    mov     %rcx, 8(%rdi)
    mov     %r8, 16(%rdi)
    mov     %r9, 24(%rdi)
    mov     %r10, 32(%rdi)
    mov     %r11, 40(%rdi)
    ret
END_FUNCTION crypto_bls_fp_add

/* crypto_bls_fp_sub(result, a, b): a - b mod p, for a, b < p. result may be a or b. */
LOCAL_FUNCTION crypto_bls_fp_sub
    UNWIND_END_PROLOGUE
    mov     (%rsi), %rax
    mov     8(%rsi), %rcx
    mov     16(%rsi), %r8
    mov     24(%rsi), %r9
    mov     32(%rsi), %r10
    mov     40(%rsi), %r11
    sub     (%rdx), %rax
    sbb     8(%rdx), %rcx
    sbb     16(%rdx), %r8
    sbb     24(%rdx), %r9
    sbb     32(%rdx), %r10
    sbb     40(%rdx), %r11
    sbb     %rsi, %rsi                      /* all ones on borrow */
    mov     900f(%rip), %rdx
    and     %rsi, %rdx
    add     %rdx, %rax
    mov     %rax, (%rdi)
    sbb     %rax, %rax                      /* save carry across and */
    mov     900f+8(%rip), %rdx
    and     %rsi, %rdx
    neg     %rax                           /* restore carry */
    adc     %rdx, %rcx
    mov     %rcx, 8(%rdi)
    sbb     %rax, %rax                      /* save carry across and */
    mov     900f+16(%rip), %rdx
    and     %rsi, %rdx
    neg     %rax                           /* restore carry */
    adc     %rdx, %r8
    mov     %r8, 16(%rdi)
    sbb     %rax, %rax                      /* save carry across and */
    mov     900f+24(%rip), %rdx
    and     %rsi, %rdx
    neg     %rax                           /* restore carry */
    adc     %rdx, %r9
    mov     %r9, 24(%rdi)
    sbb     %rax, %rax                      /* save carry across and */
    mov     900f+32(%rip), %rdx
    and     %rsi, %rdx
    neg     %rax                           /* restore carry */
    adc     %rdx, %r10
    mov     %r10, 32(%rdi)
    sbb     %rax, %rax                      /* save carry across and */
    mov     900f+40(%rip), %rdx
    and     %rsi, %rdx
    neg     %rax                           /* restore carry */
    adc     %rdx, %r11
    mov     %r11, 40(%rdi)
    ret
END_FUNCTION crypto_bls_fp_sub

    .fill 136, 1, 0x90        /* preserve preceding layout */

/* Retired legacy FpPow slot; preserve layout without a callable entry. */
.set FW_ACC, 0
.set FW_TAB, 48
.set FW_SIZE, 48 + 16 * 48 + 8
    .p2align 4
    .fill 658, 1, 0x90  /* retired FpPow slot */

/*
 * crypto_bls_fp_inverse(a, result) -> CRYPTO_OK: computes a^(p - 2) with
 * the fixed public exponent, including the zero input. The buffers are disjoint.
 */
LOCAL_FUNCTION crypto_bls_fp_inverse
    ENTER   8
    mov     %rsi, %rdx
    lea     917f(%rip), %rsi
    .fill   6, 1, 0x90
    call    crypto_bls_fp_pow
    mov     $CRYPTO_OK, %eax
    LEAVE   8
END_FUNCTION crypto_bls_fp_inverse

/* Preserve the following linked function addresses. */
    .fill   1144, 1, 0x90

/*
 * crypto_bls_fp_sqrt(a, result) -> status: c = a^((p + 1) / 4) (Fp.sqrt).
 * CRYPTO_OK and c when c * c = a; CRYPTO_INVALID_ENCODING when a is not a
 * square, and nothing is written. The buffers are disjoint.
 */
.set FS_C, 0
.set FS_CC, 48
.set FS_SIZE, 104
LOCAL_FUNCTION crypto_bls_fp_sqrt
    ENTER   FS_SIZE
    mov     %rsi, %rbx
    mov     %rdi, %rbp
    mov     %rdi, %rdi
    lea     918f(%rip), %rsi
    lea     FS_C(%rsp), %rdx
    call    crypto_bls_fp_pow
    C3      crypto_bls_fp_mul_standard, %rsp, FS_C, %rsp, FS_C, %rsp, FS_CC
    EQUAL   %rsp, FS_CC, %rbp, 0, 48
    jne     9f
    COPY    %rbx, 0, %rsp, FS_C, 48
    mov     $CRYPTO_OK, %eax
    LEAVE   FS_SIZE
9:  mov     $CRYPTO_INVALID_ENCODING, %eax
    LEAVE   FS_SIZE
END_FUNCTION crypto_bls_fp_sqrt

.set FB_N, 0
.set FB_SIZE, 56
    .p2align 4
    .fill 0xcb, 1, 0x90  /* preserve retired parser layout */



/* crypto_bls_fp_to_bytes(a, bytes): the 48 big-endian bytes of a (Fp.toBytesBE). */
.set FT_N, 0
.set FT_SIZE, 56
LOCAL_FUNCTION crypto_bls_fp_to_bytes
    ENTER   FT_SIZE
    mov     %rsi, %rbx
    lea     FT_N(%rsp), %rsi
    call    crypto_bls_fp_canonical
    .irp i, 0, 1, 2, 3, 4, 5
    mov     FT_N+8*\i(%rsp), %rax
    bswap   %rax
    mov     %rax, 40-8*\i(%rbx)
    .endr
    and     $0, %eax
    LEAVE   FT_SIZE
END_FUNCTION crypto_bls_fp_to_bytes

/*
 * crypto_bls_fp_sign_bit(a, bit): the u64 1 when the value y of a satisfies
 * y > p - y (Fp.signBit), else 0.
 */
.set FG_Y, 0
.set FG_SIZE, 56
LOCAL_FUNCTION crypto_bls_fp_sign_bit
    ENTER   FG_SIZE
    mov     %rsi, %rbx
    lea     FG_Y(%rsp), %rsi
    call    crypto_bls_fp_canonical
    mov     900f(%rip), %rax                /* d = p - y */
    sub     FG_Y(%rsp), %rax
    mov     900f+8(%rip), %rcx
    sbb     FG_Y+8(%rsp), %rcx
    mov     900f+16(%rip), %rdx
    sbb     FG_Y+16(%rsp), %rdx
    mov     900f+24(%rip), %r8
    sbb     FG_Y+24(%rsp), %r8
    mov     900f+32(%rip), %r9
    sbb     FG_Y+32(%rsp), %r9
    mov     900f+40(%rip), %r10
    sbb     FG_Y+40(%rsp), %r10
    sub     FG_Y(%rsp), %rax                /* d - y borrows when y > d */
    sbb     FG_Y+8(%rsp), %rcx
    sbb     FG_Y+16(%rsp), %rdx
    sbb     FG_Y+24(%rsp), %r8
    sbb     FG_Y+32(%rsp), %r9
    sbb     FG_Y+40(%rsp), %r10
    setc    %al
    movzbl  %al, %eax
    mov     %rax, (%rbx)
    and     $0, %eax
    LEAVE   FG_SIZE
END_FUNCTION crypto_bls_fp_sign_bit

/* ---------------------------------------------------------------- G1 */

/* crypto_bls_g1_double(point, result) -> status: G1.double; disjoint buffers. */
.set GD_A, 0
.set GD_B, 48
.set GD_C, 96
.set GD_D, 144
.set GD_E, 192
.set GD_F, 240
.set GD_T, 288
.set GD_X, 336
.set GD_Y, 384
.set GD_Z, 432
.set GD_SIZE, 488
/* Retired private double slot; retain established downstream layout. */
.p2align 4
.fill 1171, 1, 0

/* crypto_bls_g1_add(first, second, point) -> status: first + second (G1.add). point may be first or second. */
.set GA_Z1Z1, 0
.set GA_Z2Z2, 48
.set GA_U1, 96
.set GA_U2, 144
.set GA_S1, 192
.set GA_S2, 240
.set GA_H, 288
.set GA_I, 336
.set GA_J, 384
.set GA_R, 432
.set GA_V, 480
.set GA_T, 528
.set GA_X, 576
.set GA_Y, 624
.set GA_Z, 672
.set GA_SIZE, 728
FUNCTION crypto_bls_g1_add
    ENTER   GA_SIZE
    mov     %rdi, %rbx                      /* first */
    mov     %rsi, %rbp                      /* second */
    mov     %rdx, %r12                      /* point */
    /* Reuse dead field slots so each standard child has a disjoint output. */
    C3      crypto_bls_fp_mul_standard, %rbx, 96, %rbx, 96, %rsp, GA_Z1Z1
    C3      crypto_bls_fp_mul_standard, %rbp, 96, %rbp, 96, %rsp, GA_Z2Z2
    C3      crypto_bls_fp_mul_standard, %rbx, 0, %rsp, GA_Z2Z2, %rsp, GA_U1
    C3      crypto_bls_fp_mul_standard, %rbp, 0, %rsp, GA_Z1Z1, %rsp, GA_U2
    C3      crypto_bls_fp_mul_standard, %rbx, 48, %rbp, 96, %rsp, GA_T
    C3      crypto_bls_fp_mul_standard, %rsp, GA_T, %rsp, GA_Z2Z2, %rsp, GA_S1
    C3      crypto_bls_fp_mul_standard, %rbp, 48, %rbx, 96, %rsp, GA_T
    C3      crypto_bls_fp_mul_standard, %rsp, GA_T, %rsp, GA_Z1Z1, %rsp, GA_S2
    C3      crypto_bls_fp_sub_standard, %rsp, GA_U2, %rsp, GA_U1, %rsp, GA_H
    C3      crypto_bls_fp_add_standard, %rsp, GA_H, %rsp, GA_H, %rsp, GA_T
    C3      crypto_bls_fp_mul_standard, %rsp, GA_T, %rsp, GA_T, %rsp, GA_I
    C3      crypto_bls_fp_mul_standard, %rsp, GA_H, %rsp, GA_I, %rsp, GA_J
    C3      crypto_bls_fp_sub_standard, %rsp, GA_S2, %rsp, GA_S1, %rsp, GA_T
    C3      crypto_bls_fp_add_standard, %rsp, GA_T, %rsp, GA_T, %rsp, GA_R
    C3      crypto_bls_fp_mul_standard, %rsp, GA_U1, %rsp, GA_I, %rsp, GA_V
    C3      crypto_bls_fp_mul_standard, %rsp, GA_R, %rsp, GA_R, %rsp, GA_T
    C3      crypto_bls_fp_sub_standard, %rsp, GA_T, %rsp, GA_J, %rsp, GA_X
    C3      crypto_bls_fp_sub_standard, %rsp, GA_X, %rsp, GA_V, %rsp, GA_T
    C3      crypto_bls_fp_sub_standard, %rsp, GA_T, %rsp, GA_V, %rsp, GA_X
    C3      crypto_bls_fp_sub_standard, %rsp, GA_V, %rsp, GA_X, %rsp, GA_T
    C3      crypto_bls_fp_mul_standard, %rsp, GA_R, %rsp, GA_T, %rsp, GA_Z
    C3      crypto_bls_fp_add_standard, %rsp, GA_S1, %rsp, GA_S1, %rsp, GA_T
    C3      crypto_bls_fp_mul_standard, %rsp, GA_T, %rsp, GA_J, %rsp, GA_I
    C3      crypto_bls_fp_sub_standard, %rsp, GA_Z, %rsp, GA_I, %rsp, GA_Y
    C3      crypto_bls_fp_add_standard, %rbx, 96, %rbp, 96, %rsp, GA_T
    C3      crypto_bls_fp_mul_standard, %rsp, GA_T, %rsp, GA_T, %rsp, GA_I
    C3      crypto_bls_fp_sub_standard, %rsp, GA_I, %rsp, GA_Z1Z1, %rsp, GA_T
    C3      crypto_bls_fp_sub_standard, %rsp, GA_T, %rsp, GA_Z2Z2, %rsp, GA_I
    C3      crypto_bls_fp_mul_standard, %rsp, GA_I, %rsp, GA_H, %rsp, GA_Z
    /* Evaluate both candidates, then select one without exposing the case. */
    mov     %rbx, %rdi
    lea     GA_H(%rsp), %rsi
    call    crypto_bls_g1_double

    mov     %rbx, %rdi
    mov     %rbp, %rsi
    mov     %rsp, %rdx
    call    crypto_bls_g1_add_select
    COPY    %r12, 0, %rsp, GA_X, 144
    mov     $CRYPTO_OK, %eax
    LEAVE   GA_SIZE
    .fill   1049, 1, 0x90                 /* retain downstream symbol addresses */
END_FUNCTION crypto_bls_g1_add

/*
 * crypto_bls_g1_add_affine(point, xy, result) -> status: point + (x, y), for the
 * affine (x, y) of a point that is not the point at infinity
 * (madd-2007-bl). Each coordinate is that of crypto_bls_g1_add with second =
 * (x, y, 1): with z1z1 = Z1^2, u2 = x z1z1 and s2 = y Z1 z1z1, h = u2 - X1,
 * hh = h^2, i = 4 hh, j = h i, r = 2 (s2 - Y1), v = X1 i, X3 = r^2 - j - 2 v,
 * Y3 = r (v - X3) - 2 Y1 j, Z3 = (Z1 + h)^2 - z1z1 - hh = 2 Z1 h. result is
 * disjoint from both inputs.
 */
.set GB_Z1Z1, 0
.set GB_U2, 48
.set GB_S2, 96
.set GB_H, 144
.set GB_HH, 192
.set GB_I, 240
.set GB_J, 288
.set GB_R, 336
.set GB_V, 384
.set GB_T, 432
.set GB_X, 480
.set GB_Y, 528
.set GB_Z, 576
.set GB_SIZE, 632
LOCAL_FUNCTION crypto_bls_g1_add_affine
    ENTER   GB_SIZE
    mov     %rdx, %rbx                      /* result */
    mov     %rdi, %rbp                      /* point */
    mov     %rsi, %r12                      /* xy */
    IS_ZERO %rbp, 96, 48
    jnz     1f
    COPY    %rbx, 0, %r12, 0, 96              /* point at infinity: (x, y, 1) */
    SET_ONE %rbx, 96
    jmp     5f
1:  C3      crypto_bls_fp_mul_standard, %rbp, 96, %rbp, 96, %rsp, GB_Z1Z1
    C3      crypto_bls_fp_mul_standard, %r12, 0, %rsp, GB_Z1Z1, %rsp, GB_U2
    C3      crypto_bls_fp_mul_standard, %r12, 48, %rbp, 96, %rsp, GB_H
    C3      crypto_bls_fp_mul_standard, %rsp, GB_H, %rsp, GB_Z1Z1, %rsp, GB_S2
    EQUAL   %rbp, 0, %rsp, GB_U2, 48
    jnz     4f
    EQUAL   %rbp, 48, %rsp, GB_S2, 48
    jnz     3f
    mov     %rbp, %rdi
    mov     %rbx, %rsi
    call    crypto_bls_g1_double
    jmp     5f
3:  SET_ONE %rbx, 0                          /* opposite points: infinity */
    SET_ONE %rbx, 48
    ZERO    %rbx, 96, 48
    jmp     5f
4:  C3      crypto_bls_fp_sub_standard, %rsp, GB_U2, %rbp, 0, %rsp, GB_H     /* h = u2 - X1 */
    C3      crypto_bls_fp_mul_standard, %rsp, GB_H, %rsp, GB_H, %rsp, GB_HH   /* hh = h^2, i = 4 hh, j = h i */
    C3      crypto_bls_fp_add_standard, %rsp, GB_HH, %rsp, GB_HH, %rsp, GB_T
    C3      crypto_bls_fp_add_standard, %rsp, GB_T, %rsp, GB_T, %rsp, GB_I
    C3      crypto_bls_fp_mul_standard, %rsp, GB_H, %rsp, GB_I, %rsp, GB_J
    C3      crypto_bls_fp_sub_standard, %rsp, GB_S2, %rbp, 48, %rsp, GB_T    /* r = 2 (s2 - Y1) */
    C3      crypto_bls_fp_add_standard, %rsp, GB_T, %rsp, GB_T, %rsp, GB_R
    C3      crypto_bls_fp_mul_standard, %rbp, 0, %rsp, GB_I, %rsp, GB_V      /* v = X1 i */
    C3      crypto_bls_fp_mul_standard, %rsp, GB_R, %rsp, GB_R, %rsp, GB_T    /* X3 = r^2 - j - 2 v */
    C3      crypto_bls_fp_sub_standard, %rsp, GB_T, %rsp, GB_J, %rsp, GB_X
    C3      crypto_bls_fp_sub_standard, %rsp, GB_X, %rsp, GB_V, %rsp, GB_T
    C3      crypto_bls_fp_sub_standard, %rsp, GB_T, %rsp, GB_V, %rsp, GB_X
    C3      crypto_bls_fp_sub_standard, %rsp, GB_V, %rsp, GB_X, %rsp, GB_T    /* Y3 = r (v - X3) - 2 Y1 j */
    C3      crypto_bls_fp_mul_standard, %rsp, GB_R, %rsp, GB_T, %rsp, GB_Z
    C3      crypto_bls_fp_mul_standard, %rbp, 48, %rsp, GB_J, %rsp, GB_T
    C3      crypto_bls_fp_add_standard, %rsp, GB_T, %rsp, GB_T, %rsp, GB_I
    C3      crypto_bls_fp_sub_standard, %rsp, GB_Z, %rsp, GB_I, %rsp, GB_Y
    C3      crypto_bls_fp_add_standard, %rbp, 96, %rsp, GB_H, %rsp, GB_T     /* Z3 = (Z1 + h)^2 - z1z1 - hh */
    C3      crypto_bls_fp_mul_standard, %rsp, GB_T, %rsp, GB_T, %rsp, GB_I
    C3      crypto_bls_fp_sub_standard, %rsp, GB_I, %rsp, GB_Z1Z1, %rsp, GB_T
    C3      crypto_bls_fp_sub_standard, %rsp, GB_T, %rsp, GB_HH, %rsp, GB_Z
    COPY    %rbx, 0, %rsp, GB_X, 144
5:
    xor     %eax, %eax
    LEAVE   GB_SIZE
END_FUNCTION crypto_bls_g1_add_affine

/* Preserve the linked offsets of the following routines. */
    .fill 45, 1, 0x90        /* nop */

/* crypto_bls_g1_neg(point, negated) -> status: (X, -Y, Z) (G1.neg). */
FUNCTION crypto_bls_g1_neg
    sub     $56, %rsp
    UNWIND_ALLOC 56
    UNWIND_END_PROLOGUE
    COPY    %rsi, 0, %rdi, 0, 48
    COPY    %rsi, 96, %rdi, 96, 48
    COPY    %rsp, 0, %rdi, 48, 48
    C2      crypto_bls_fp_neg, %rsp, 0, %rsi, 48
    mov     $CRYPTO_OK, %eax
    UNWIND_BEGIN_EPILOGUE
    add     $56, %rsp
    UNWIND_FREE 56
    UNWIND_END_EPILOGUE
    ret
END_FUNCTION crypto_bls_g1_neg
    .fill 27, 1, 0x90        /* retain the following routine offsets */

/* Fixed 256-round double-and-add; select the addend without a secret branch. */
.set GM_ACC, 0
.set GM_P, 144
.set GM_TMP, 288
.set GM_SIZE, 440
LOCAL_FUNCTION crypto_bls_g1_mul
    ENTER   GM_SIZE
    mov     %rdx, %rbx
    mov     %rdi, %rbp
    mov     %rsi, %r13
    SET_ONE %rsp, GM_ACC
    SET_ONE %rsp, GM_ACC + 48
    ZERO    %rsp, GM_ACC + 96, 48
    mov     $255, %r12d
1:  C2      crypto_bls_g1_double, %rsp, GM_ACC, %rsp, GM_TMP
    SET_ONE %rsp, GM_P
    SET_ONE %rsp, GM_P + 48
    ZERO    %rsp, GM_P + 96, 48
    mov     %r12, %rcx
    shr     $6, %rcx
    mov     (%r13,%rcx,8), %rax
    mov     %r12, %rcx
    shr     %cl, %rax
    and     $1, %rax
    neg     %rax
    xor     %r8d, %r8d
2:  mov     GM_P(%rsp,%r8), %rdx
    mov     (%rbp,%r8), %rcx
    xor     %rdx, %rcx
    and     %rax, %rcx
    xor     %rcx, %rdx
    mov     %rdx, GM_P(%rsp,%r8)
    add     $8, %r8
    cmp     $144, %r8
    jne     2b
    G3      crypto_bls_g1_add, %rsp, GM_TMP, %rsp, GM_P, %rsp, GM_ACC
    sub     $1, %r12
    jns     1b
    SET_ONE %rsp, GM_P
    SET_ONE %rsp, GM_P + 48
    ZERO    %rsp, GM_P + 96, 48
    G3      crypto_bls_g1_add, %rsp, GM_ACC, %rsp, GM_P, %rbx, 0
    xor     %eax, %eax
    LEAVE   GM_SIZE
END_FUNCTION crypto_bls_g1_mul

/* crypto_bls_g1_affine(point, xy): x = X / Z^2, y = Y / Z^3 (G1.toAffine); 0 and 0 at infinity. */
.set GF_ZI, 0
.set GF_ZI2, 48
.set GF_ZI3, 96
.set GF_SIZE, 152
LOCAL_FUNCTION crypto_bls_g1_affine
    ENTER   GF_SIZE
    mov     %rsi, %rbx
    mov     %rdi, %rbp
    C2      crypto_bls_fp_inverse, %rbp, 96, %rsp, GF_ZI
    C3      crypto_bls_fp_mul_standard, %rsp, GF_ZI, %rsp, GF_ZI, %rsp, GF_ZI2
    C3      crypto_bls_fp_mul_standard, %rsp, GF_ZI2, %rsp, GF_ZI, %rsp, GF_ZI3
    C3      crypto_bls_fp_mul_standard, %rbp, 0, %rsp, GF_ZI2, %rbx, 0
    C3      crypto_bls_fp_mul_standard, %rbp, 48, %rsp, GF_ZI3, %rbx, 48
    xor     %eax, %eax
    LEAVE   GF_SIZE
END_FUNCTION crypto_bls_g1_affine
/* Keep the following linked field routines at their existing addresses. */
.space 0x6e

/*
 * crypto_bls_g1_in_subgroup(point, valid): the u64 1 when r * point is the point at infinity, or point is, else 0.
 * For a point P of E1 this holds exactly when sigma(P) = -x^2 P, with sigma(x, y) = (beta x, y)
 * (docs/reference/bls12-381.md), so it computes x^2 P = |x| (|x| P) and compares: beta X Zt^2 = Xt Z^2 and
 * Y Zt^3 = -Yt Z^3.
 */
.set GS_T, 0
.set GS_A, 144
.set GS_B, 192
.set GS_C, 240
.set GS_D, 288
.set GS_SIZE, 344
LOCAL_FUNCTION crypto_bls_g1_in_subgroup
    ENTER   GS_SIZE
    mov     %rdi, %rbx
    mov     %rsi, %rbp
    IS_ZERO %rbx, 96, 48
    setz    %r12b                           /* P is infinity */
    mov     %rbx, %rdi                      /* t = |x| (|x| P) */
    lea     926f(%rip), %rsi
    lea     GS_A(%rsp), %rdx
    call    crypto_bls_g1_mul
    lea     GS_A(%rsp), %rdi
    lea     926f(%rip), %rsi
    mov     %rsp, %rdx
    call    crypto_bls_g1_mul
    IS_ZERO %rsp, GS_T + 96, 48
    setnz   %r13b                           /* t is finite */
    C3      crypto_bls_fp_mul_standard, %rsp, GS_T + 96, %rsp, GS_T + 96, %rsp, GS_A
    C3      crypto_bls_fp_mul_standard, %rbx, 96, %rbx, 96, %rsp, GS_B
    mov     %rbx, %rdi
    lea     928f(%rip), %rsi
    lea     GS_C(%rsp), %rdx
    call    crypto_bls_fp_mul_standard
    C3      crypto_bls_fp_mul_standard, %rsp, GS_C, %rsp, GS_A, %rsp, GS_D
    C3      crypto_bls_fp_mul_standard, %rsp, GS_T, %rsp, GS_B, %rsp, GS_C
    EQUAL   %rsp, GS_D, %rsp, GS_C, 48
    setz    %al
    and     %al, %r13b
    C3      crypto_bls_fp_mul_standard, %rsp, GS_A, %rsp, GS_T + 96, %rsp, GS_C
    C3      crypto_bls_fp_mul_standard, %rsp, GS_B, %rbx, 96, %rsp, GS_A
    C3      crypto_bls_fp_mul_standard, %rbx, 48, %rsp, GS_C, %rsp, GS_B
    C3      crypto_bls_fp_mul_standard, %rsp, GS_T + 48, %rsp, GS_A, %rsp, GS_C
    C3      crypto_bls_fp_add_standard, %rsp, GS_B, %rsp, GS_C, %rsp, GS_A
    IS_ZERO %rsp, GS_A, 48
    setz    %al
    and     %r13b, %al
    or      %r12b, %al
    movzbl  %al, %eax
    mov     %rax, (%rbp)
    xor     %eax, %eax
    LEAVE   GS_SIZE
END_FUNCTION crypto_bls_g1_in_subgroup
    .fill 0x1b9, 1, 0x90  /* Preserve verified child and pool placement. */

/* ZF set when bytes 1 to n - 1 at rs are all zero. Uses rax, rcx. */
.macro TAIL_ZERO rs, n
    movzbl  1(\rs), %eax
    movzwl  2(\rs), %ecx
    or      %rcx, %rax
    mov     4(\rs), %ecx
    or      %rcx, %rax
    .irp i, 8, 16, 24, 32, 40, 48, 56, 64, 72, 80, 88
    .if \i < \n
    or      \i(\rs), %rax
    .endif
    .endr
    test    %rax, %rax
.endm

/*
 * crypto_bls_g1_uncompress(bytes, point) -> status: the point of a
 * compressed form (G1.uncompress), without the subgroup check.
 * CRYPTO_INVALID_ENCODING otherwise; nothing is written then.
 */
.set GU_X, 0
.set GU_Y, 48
.set GU_Z, 96
.set GU_RHS, 144
.set GU_BIT, 192
.set GU_SIZE, 216
LOCAL_FUNCTION crypto_bls_g1_uncompress
    ENTER   GU_SIZE
    mov     %rdi, %rbx
    mov     %rsi, %rbp
    movzbl  (%rbx), %r12d
    test    $0x80, %r12d
    jz      8f
    test    $0x40, %r12d
    jz      2f
    cmp     $0xC0, %r12d
    jne     8f
    TAIL_ZERO %rbx, 48
    jnz     8f
    SET_ONE %rbp, 0
    SET_ONE %rbp, 48
    ZERO    %rbp, 96, 48
    jmp     9f
2:  COPY    %rsp, GU_RHS, %rbx, 0, 48
    andb    $0x1F, GU_RHS(%rsp)
    C2      crypto_bls_fp_from_bytes, %rsp, GU_RHS, %rsp, GU_X
    test    %rax, %rax
    jnz     8f
    C3      crypto_bls_fp_mul_standard, %rsp, GU_X, %rsp, GU_X, %rsp, GU_RHS
    lea     GU_RHS(%rsp), %rdi
    lea     GU_X(%rsp), %rsi
    .byte   0x48, 0x8d, 0x94, 0x24          /* lea GU_Y(%rsp), %rdx; disp32 keeps call offsets */
    .long   GU_Y
    call    crypto_bls_fp_mul_standard
    .byte   0x48, 0x8d, 0xbc, 0x24          /* lea GU_Y(%rsp), %rdi; disp32 keeps call offsets */
    .long   GU_Y
    lea     923f(%rip), %rsi
    lea     GU_RHS(%rsp), %rdx
    call    crypto_bls_fp_add_standard
    C2      crypto_bls_fp_sqrt, %rsp, GU_RHS, %rsp, GU_Y
    test    %rax, %rax
    jnz     8f
    C2      crypto_bls_fp_sign_bit, %rsp, GU_Y, %rsp, GU_BIT
    mov     %r12d, %eax
    shr     $5, %eax
    and     $1, %eax
    cmp     GU_BIT(%rsp), %rax
    je      3f
    COPY    %rsp, GU_RHS, %rsp, GU_Y, 48
    C2      crypto_bls_fp_neg, %rsp, GU_RHS, %rsp, GU_Y
3:  SET_ONE %rsp, GU_Z
    COPY    %rbp, 0, %rsp, GU_X, 144
9:  mov     $CRYPTO_OK, %eax
    LEAVE   GU_SIZE
8:  mov     $CRYPTO_INVALID_ENCODING, %eax
    LEAVE   GU_SIZE
END_FUNCTION crypto_bls_g1_uncompress

/* crypto_bls_g1_decode(bytes, point) -> status: G1.uncompress, then the subgroup check (decodeG1Export). */
.set GE_P, 0
.set GE_V, 144
.set GE_SIZE, 168
FUNCTION crypto_bls_g1_decode
    ENTER   GE_SIZE
    mov     %rdi, %rbx
    mov     %rsi, %rbp
    lea     GE_P(%rsp), %rsi
    call    crypto_bls_g1_uncompress
    test    %rax, %rax
    jnz     8f
    C2      crypto_bls_g1_in_subgroup, %rsp, GE_P, %rsp, GE_V
    cmpq    $0, GE_V(%rsp)
    je      8f
    COPY    %rbp, 0, %rsp, GE_P, 144
    mov     $CRYPTO_OK, %eax
    LEAVE   GE_SIZE
8:  mov     $CRYPTO_INVALID_ENCODING, %eax
    LEAVE   GE_SIZE
END_FUNCTION crypto_bls_g1_decode

/* crypto_bls_g1_compress(point, bytes) -> status: G1.compress. */
.set GC_XY, 0
.set GC_BIT, 96
.set GC_SIZE, 120
FUNCTION crypto_bls_g1_compress
    ENTER   GC_SIZE
    mov     %rdi, %rbx
    mov     %rsi, %rbp
    IS_ZERO %rbx, 96, 48
    mov     $0x80, %r12d
    mov     $0xC0, %eax
    cmove   %rax, %r12
    C2      crypto_bls_g1_affine, %rbx, 0, %rsp, GC_XY
    C2      crypto_bls_fp_to_bytes, %rsp, GC_XY, %rbp, 0
    C2      crypto_bls_fp_sign_bit, %rsp, GC_XY + 48, %rsp, GC_BIT
    mov     GC_BIT(%rsp), %rax
    shl     $5, %eax
    or      %r12d, %eax
    or      %al, (%rbp)
    mov     $CRYPTO_OK, %eax
    LEAVE   GC_SIZE
END_FUNCTION crypto_bls_g1_compress

/* Keep the subsequent linked BLS entry addresses stable. */
.space 0x2b

/* ---------------------------------------------------------------- Fp2 */

.macro F2MUL ra, oa, rb, ob, rc, oc
    C3      crypto_bls_fp2_mul, \rb, \ob, \rc, \oc, \ra, \oa
.endm

/* Use caller-owned scratch when the final destination overlaps an input. */
.macro F2MUL_TMP tmp, ra, oa, rb, ob, rc, oc
    F2MUL   %rsp, \tmp, \rb, \ob, \rc, \oc
    lea     \tmp(%rsp), %rcx
    lea     \oa(\ra), %rdx
    mov     $12, %r8d
81: mov     (%rcx), %rax
    mov     %rax, (%rdx)
    add     $8, %rcx
    add     $8, %rdx
    dec     %r8d
    jnz     81b
.endm
.macro F2SQR ra, oa, rb, ob
    C2      crypto_bls_fp2_square, \rb, \ob, \ra, \oa
.endm
.macro F2ADD ra, oa, rb, ob, rc, oc
    C3      crypto_bls_fp2_add_compat, \ra, \oa, \rb, \ob, \rc, \oc
.endm
.macro F2SUB ra, oa, rb, ob, rc, oc
    C3      crypto_bls_fp2_sub_compat, \ra, \oa, \rb, \ob, \rc, \oc
.endm

/* Private compatibility entry for callers still using output-first, alias-capable addition. */
LOCAL_FUNCTION crypto_bls_fp2_add_compat
    ENTER   8
    mov     %rdi, %rbx
    mov     %rsi, %rbp
    mov     %rdx, %r12
    FADD    %rbx, 0, %rbp, 0, %r12, 0
    FADD    %rbx, 48, %rbp, 48, %r12, 48
    LEAVE   8
END_FUNCTION crypto_bls_fp2_add_compat

/* Private compatibility entry for callers still using output-first, alias-capable subtraction. */
LOCAL_FUNCTION crypto_bls_fp2_sub_compat
    ENTER   8
    mov     %rdi, %rbx
    mov     %rsi, %rbp
    mov     %rdx, %r12
    FSUB    %rbx, 0, %rbp, 0, %r12, 0
    FSUB    %rbx, 48, %rbp, 48, %r12, 48
    LEAVE   8
END_FUNCTION crypto_bls_fp2_sub_compat

/* crypto_bls_fp2_neg_legacy(result, a): -a (Fp2.neg). result may be a. */
LOCAL_FUNCTION crypto_bls_fp2_neg_legacy
    ENTER   56
    mov     %rdi, %rbx
    mov     %rsi, %rbp
    COPY    %rsp, 0, %rbp, 0, 48
    C2      crypto_bls_fp_neg, %rsp, 0, %rbx, 0
    COPY    %rsp, 0, %rbp, 48, 48
    C2      crypto_bls_fp_neg, %rsp, 0, %rbx, 48
    LEAVE   56
END_FUNCTION crypto_bls_fp2_neg_legacy

/*
 * crypto_bls_fp2_mul(a, b, result) -> CRYPTO_OK: a * b (Fp2.mul) with three products in Fp
 * (Karatsuba): t0 = a0 b0, t1 = a1 b1, c0 = t0 - t1, c1 = (a0 + a1)(b0 + b1)
 * - t0 - t1 = a0 b1 + a1 b0. Output is disjoint from both inputs.
 */
.set M2_T0, 0
.set M2_T1, 48
.set M2_T2, 96
.set M2_T3, 144
.set M2_SIZE, 200
.set F2M_SIZE, 200
LOCAL_FUNCTION crypto_bls_fp2_mul
    ENTER   F2M_SIZE
    mov     %rdi, %rbp
    mov     %rsi, %r12
    mov     %rdx, %rbx
    C3      crypto_bls_fp_add_standard, %rbp, 0, %rbp, 48, %rsp, 0
    C3      crypto_bls_fp_add_standard, %r12, 0, %r12, 48, %rsp, 48
    C3      crypto_bls_fp_mul_standard, %rsp, 0, %rsp, 48, %rsp, 96
    C3      crypto_bls_fp_mul_standard, %rbp, 0, %r12, 0, %rsp, 0
    C3      crypto_bls_fp_mul_standard, %rbp, 48, %r12, 48, %rsp, 48
    C3      crypto_bls_fp_sub_standard, %rsp, 96, %rsp, 0, %rsp, 144
    C3      crypto_bls_fp_sub_standard, %rsp, 144, %rsp, 48, %rbx, 48
    C3      crypto_bls_fp_sub_standard, %rsp, 0, %rsp, 48, %rbx, 0
    xor     %eax, %eax
    LEAVE   F2M_SIZE
END_FUNCTION crypto_bls_fp2_mul
    .fill   94, 1, 0x90

/*
 * crypto_bls_fp2_square(a, result) -> CRYPTO_OK: a^2 = ((a0 + a1)(a0 - a1), 2 a0 a1), with
 * two products in Fp. Buffers are disjoint.
 */
LOCAL_FUNCTION crypto_bls_fp2_square
    ENTER   M2_SIZE
    mov     %rsi, %rbx
    mov     %rdi, %rbp
    C3      crypto_bls_fp_add_standard, %rbp, 0, %rbp, 48, %rsp, M2_T0
    C3      crypto_bls_fp_sub_standard, %rbp, 0, %rbp, 48, %rsp, M2_T1
    C3      crypto_bls_fp_mul_standard, %rbp, 0, %rbp, 48, %rsp, M2_T2
    C3      crypto_bls_fp_mul_standard, %rsp, M2_T0, %rsp, M2_T1, %rbx, 0
    C3      crypto_bls_fp_add_standard, %rsp, M2_T2, %rsp, M2_T2, %rbx, 48
    LEAVE   M2_SIZE
END_FUNCTION crypto_bls_fp2_square

/* Reserved text extent preserves the linked layout of following entry points. */
    .p2align 4
    .zero   71

/* crypto_bls_fp2_mul_nr_compat(result, a): a (1 + u) = (a0 - a1, a0 + a1) (Fp2.mulByOnePlusI). result may be a. */
.set MN_T, 0
.set MN_SIZE, 56
LOCAL_FUNCTION crypto_bls_fp2_mul_nr_compat
    ENTER   MN_SIZE
    mov     %rdi, %rbx
    mov     %rsi, %rbp
    FSUB    %rsp, MN_T, %rbp, 0, %rbp, 48
    FADD    %rbx, 48, %rbp, 0, %rbp, 48
    COPY    %rbx, 0, %rsp, MN_T, 48
    LEAVE   MN_SIZE
END_FUNCTION crypto_bls_fp2_mul_nr_compat

/* crypto_bls_fp2_inverse(a, result) -> CRYPTO_OK: (a0 / n, -a1 / n), n = a0^2 + a1^2 (Fp2.inverse). Buffers are disjoint. */
.set I2_N, 0
.set I2_T, 48
.set I2_SIZE, 104
LOCAL_FUNCTION crypto_bls_fp2_inverse
    ENTER   I2_SIZE
    mov     %rsi, %rbx
    mov     %rdi, %rbp
    C3      crypto_bls_fp_mul_standard, %rbp, 0, %rbp, 0, %rsp, I2_N
    C3      crypto_bls_fp_mul_standard, %rbp, 48, %rbp, 48, %rsp, I2_T
    C3      crypto_bls_fp_add_standard, %rsp, I2_N, %rsp, I2_T, %rbx, 0
    mov     %rbx, %rdi
    mov     %rsp, %rsi
    call    crypto_bls_fp_inverse
    C3      crypto_bls_fp_mul_standard, %rbp, 0, %rsp, I2_N, %rbx, 0
    C3      crypto_bls_fp_mul_standard, %rbp, 48, %rsp, I2_N, %rsp, I2_T
    C2      crypto_bls_fp_neg, %rsp, I2_T, %rbx, 48
    xor     %eax, %eax
    LEAVE   I2_SIZE
END_FUNCTION crypto_bls_fp2_inverse

/*
 * crypto_bls_fp2_sqrt(a, result) -> status: exact EthLib complex-method root.
 * Only the final returned status controls whether the result is written.
 * Real-input selection and the root orientation use value selection.
 * The input and output are disjoint.
 */
.macro Q2_EQUAL lo, hi
    lea     \lo(%rsp), %rcx
    lea     \hi(%rsp), %rdx
    xor     %eax, %eax
    mov     $6, %r9d
81: mov     (%rcx), %r8
    xor     (%rdx), %r8
    or      %r8, %rax
    add     $8, %rcx
    add     $8, %rdx
    dec     %r9d
    jnz     81b
    test    %rax, %rax
.endm

.set Q2_S, 0
.set Q2_T, 48
.set Q2_C0, 96
.set Q2_C1, 144
.set Q2_SIZE, 200
LOCAL_FUNCTION crypto_bls_fp2_sqrt
    ENTER   Q2_SIZE
    mov     %rsi, %rbx                      /* pending output */
    mov     %rdi, %rbp                      /* input */
    lea     918f(%rip), %r14
    C3      crypto_bls_fp_mul_standard, %rbp, 0, %rbp, 0, %rsp, Q2_C0     /* norm */
    C3      crypto_bls_fp_mul_standard, %rbp, 48, %rbp, 48, %rsp, Q2_S
    C3      crypto_bls_fp_add_standard, %rsp, Q2_C0, %rsp, Q2_S, %rsp, Q2_T
    C3      crypto_bls_fp_pow, %rsp, Q2_T, %r14, 0, %rsp, Q2_S
    C3      crypto_bls_fp_mul_standard, %rsp, Q2_S, %rsp, Q2_S, %rsp, Q2_C0
    Q2_EQUAL Q2_C0, Q2_T
    sete    %r12b                           /* norm is a square */
    C3      crypto_bls_fp_add_standard, %rbp, 0, %rsp, Q2_S, %rsp, Q2_C0
    lea     Q2_C0(%rsp), %rdi
    lea     Q2_T(%rsp), %rdx
    lea     903f(%rip), %rsi
    call    crypto_bls_fp_mul_standard
    mov     48(%rbp), %rax                 /* delta := a0 on real inputs */
    or      56(%rbp), %rax
    or      64(%rbp), %rax
    or      72(%rbp), %rax
    or      80(%rbp), %rax
    or      88(%rbp), %rax
    test    %rax, %rax
    .set Q2_I, 0
    .rept 6
        mov     Q2_I(%rbp), %rdx
        mov     (Q2_T+Q2_I)(%rsp), %rsi
        cmovz   %rdx, %rsi
        mov     %rsi, (Q2_T+Q2_I)(%rsp)
        .set Q2_I, Q2_I+8
    .endr
    C3      crypto_bls_fp_pow, %rsp, Q2_T, %r14, 0, %rsp, Q2_C0
    C3      crypto_bls_fp_mul_standard, %rsp, Q2_C0, %rsp, Q2_C0, %rsp, Q2_S
    Q2_EQUAL Q2_S, Q2_T
    sete    %r13b                           /* candidate squares to delta */
    C3      crypto_bls_fp_add_standard, %rsp, Q2_C0, %rsp, Q2_C0, %rsp, Q2_T
    C2      crypto_bls_fp_inverse, %rsp, Q2_T, %rsp, Q2_S
    C3      crypto_bls_fp_mul_standard, %rbp, 48, %rsp, Q2_S, %rsp, Q2_C1
    test    %r12b, %r12b
    jz      8f                              /* public return status */
    test    %r13b, %r13b
    .set Q2_I, 0
    .rept 6
        mov     (Q2_C0+Q2_I)(%rsp), %rax
        mov     (Q2_C1+Q2_I)(%rsp), %rdx
        mov     %rax, %rsi
        cmovz   %rdx, %rax
        cmovz   %rsi, %rdx
        mov     %rax, Q2_I(%rbx)
        mov     %rdx, (48+Q2_I)(%rbx)
        .set Q2_I, Q2_I+8
    .endr
    xor     %eax, %eax
    jmp     9f
8:  mov     $CRYPTO_INVALID_ENCODING, %eax
9:  LEAVE   Q2_SIZE
    /* Keep unchanged linked function and constant addresses. */
    .fill 12, 1, 0x90
END_FUNCTION crypto_bls_fp2_sqrt

/* crypto_bls_fp2_sign_bit(a, bit): Fp2.signBit: that of c1 when c1 is not 0, else that of c0. */
/* Retired slot: preserve all subsequent linked addresses. */
    .fill 0x7f, 1, 0x90

/* ---------------------------------------------------------------- G2 */

/* crypto_bls_g2_double(point, result): 2 * point (G2.double). */
/* Rotate five work slots so each Fp2 call has a disjoint output. */
.set HD_C, 0
.set HD_X, 96
.set HD_Y, 192
.set HD_Z, 288
.set HD_T, 384
.set HD_SIZE, 488
LOCAL_FUNCTION crypto_bls_g2_double
    ENTER   HD_SIZE
    mov     %rsi, %rbx
    mov     %rdi, %rbp
    C2      crypto_bls_fp2_square, %rbp, 0, %rsp, HD_C
    C2      crypto_bls_fp2_square, %rbp, 96, %rsp, HD_X
    C2      crypto_bls_fp2_square, %rsp, HD_X, %rsp, HD_Y
    C3      crypto_bls_fp2_add, %rbp, 0, %rsp, HD_X, %rsp, HD_Z
    C2      crypto_bls_fp2_square, %rsp, HD_Z, %rsp, HD_X
    C3      crypto_bls_fp2_sub, %rsp, HD_X, %rsp, HD_C, %rsp, HD_Z
    C3      crypto_bls_fp2_sub, %rsp, HD_Z, %rsp, HD_Y, %rsp, HD_X
    C3      crypto_bls_fp2_add, %rsp, HD_X, %rsp, HD_X, %rsp, HD_Z
    C3      crypto_bls_fp2_add, %rsp, HD_C, %rsp, HD_C, %rsp, HD_X
    C3      crypto_bls_fp2_add, %rsp, HD_X, %rsp, HD_C, %rsp, HD_T
    C2      crypto_bls_fp2_square, %rsp, HD_T, %rsp, HD_X
    C3      crypto_bls_fp2_sub, %rsp, HD_X, %rsp, HD_Z, %rsp, HD_C
    C3      crypto_bls_fp2_sub, %rsp, HD_C, %rsp, HD_Z, %rsp, HD_X
    C3      crypto_bls_fp2_sub, %rsp, HD_Z, %rsp, HD_X, %rsp, HD_C
    C3      crypto_bls_fp2_mul, %rsp, HD_T, %rsp, HD_C, %rsp, HD_Z
    C3      crypto_bls_fp2_add, %rsp, HD_Y, %rsp, HD_Y, %rsp, HD_C
    C3      crypto_bls_fp2_add, %rsp, HD_C, %rsp, HD_C, %rsp, HD_Y
    C3      crypto_bls_fp2_add, %rsp, HD_Y, %rsp, HD_Y, %rsp, HD_C
    C3      crypto_bls_fp2_sub, %rsp, HD_Z, %rsp, HD_C, %rsp, HD_Y
    C3      crypto_bls_fp2_add, %rbp, 96, %rbp, 96, %rsp, HD_C
    C3      crypto_bls_fp2_mul, %rsp, HD_C, %rbp, 192, %rsp, HD_Z
    /* Select each word with the same memory accesses. */
    IS_ZERO %rbp, 192, 96
    .irp    off, 0, 8, 16, 24, 32, 40, 48, 56, 64, 72, 80, 88, 96, 104, 112, 120, 128, 136, 144, 152, 160, 168, 176, 184, 192, 200, 208, 216, 224, 232, 240, 248, 256, 264, 272, 280
    mov     HD_X+\off(%rsp), %rax
    mov     \off(%rbp), %r9
    cmovz   %r9, %rax
    mov     %rax, \off(%rbx)
    .endr
    xor     %eax, %eax
    LEAVE   HD_SIZE
    /* Preserve the surrounding symbols' linked positions. */
    .fill   292, 1, 0x90
END_FUNCTION crypto_bls_g2_double

/* crypto_bls_g2_add(first, second, result) -> CRYPTO_OK.
 * Each field output is distinct from both operands. X, Y and Z hold
 * the generic sum before the comparison masks select the final point.
 */
.set HA_Z1Z1, 0
.set HA_Z2Z2, 96
.set HA_U1, 192
.set HA_U2, 288
.set HA_S1, 384
.set HA_S2, 480
.set HA_I, 576
.set HA_J, 672
.set HA_X, 768
.set HA_Y, 864
.set HA_Z, 960
.set HA_SIZE, 1064
LOCAL_FUNCTION crypto_bls_g2_add
    ENTER   HA_SIZE
    mov     %rdi, %rbx
    mov     %rsi, %rbp
    mov     %rdx, %r12
    F2SQR   %rsp, HA_Z1Z1, %rbx, 192
    F2SQR   %rsp, HA_Z2Z2, %rbp, 192
    F2MUL   %rsp, HA_U1, %rbx, 0, %rsp, HA_Z2Z2
    F2MUL   %rsp, HA_U2, %rbp, 0, %rsp, HA_Z1Z1
    F2MUL   %rsp, HA_X, %rbx, 96, %rbp, 192
    F2MUL   %rsp, HA_S1, %rsp, HA_X, %rsp, HA_Z2Z2
    F2MUL   %rsp, HA_Y, %rbp, 96, %rbx, 192
    F2MUL   %rsp, HA_S2, %rsp, HA_Y, %rsp, HA_Z1Z1
    EQUAL   %rsp, HA_U1, %rsp, HA_U2, 96
    sete    %r14b
    movzbq  %r14b, %r14
    neg     %r14
    EQUAL   %rsp, HA_S1, %rsp, HA_S2, 96
    sete    %r15b
    movzbq  %r15b, %r15
    neg     %r15
    C3      crypto_bls_fp2_sub, %rsp, HA_U2, %rsp, HA_U1, %rsp, HA_I
    C3      crypto_bls_fp2_add, %rsp, HA_I, %rsp, HA_I, %rsp, HA_U2
    F2SQR   %rsp, HA_X, %rsp, HA_U2
    C3      crypto_bls_fp2_mul, %rsp, HA_I, %rsp, HA_X, %rsp, HA_J
    C3      crypto_bls_fp2_sub, %rsp, HA_S2, %rsp, HA_S1, %rsp, HA_U2
    C3      crypto_bls_fp2_add, %rsp, HA_U2, %rsp, HA_U2, %rsp, HA_S2
    C3      crypto_bls_fp2_mul, %rsp, HA_U1, %rsp, HA_X, %rsp, HA_Y
    F2SQR   %rsp, HA_U1, %rsp, HA_S2
    C3      crypto_bls_fp2_sub, %rsp, HA_U1, %rsp, HA_J, %rsp, HA_X
    C3      crypto_bls_fp2_sub, %rsp, HA_X, %rsp, HA_Y, %rsp, HA_U1
    C3      crypto_bls_fp2_sub, %rsp, HA_U1, %rsp, HA_Y, %rsp, HA_X
    C3      crypto_bls_fp2_sub, %rsp, HA_Y, %rsp, HA_X, %rsp, HA_U2
    C3      crypto_bls_fp2_mul, %rsp, HA_S2, %rsp, HA_U2, %rsp, HA_U1
    C3      crypto_bls_fp2_add, %rsp, HA_S1, %rsp, HA_S1, %rsp, HA_U2
    C3      crypto_bls_fp2_mul, %rsp, HA_U2, %rsp, HA_J, %rsp, HA_S2
    C3      crypto_bls_fp2_sub, %rsp, HA_U1, %rsp, HA_S2, %rsp, HA_Y
    C3      crypto_bls_fp2_add, %rbx, 192, %rbp, 192, %rsp, HA_J
    F2SQR   %rsp, HA_U2, %rsp, HA_J
    C3      crypto_bls_fp2_sub, %rsp, HA_U2, %rsp, HA_Z1Z1, %rsp, HA_U1
    C3      crypto_bls_fp2_sub, %rsp, HA_U1, %rsp, HA_Z2Z2, %rsp, HA_U2
    C3      crypto_bls_fp2_mul, %rsp, HA_U2, %rsp, HA_I, %rsp, HA_Z
    C2      crypto_bls_g2_double, %rbx, 0, %rsp, 0
    IS_ZERO %rbx, 192, 96
    sete    %r10b
    movzbq  %r10b, %r10
    neg     %r10
    IS_ZERO %rbp, 192, 96
    sete    %r11b
    movzbq  %r11b, %r11
    neg     %r11
    not     %r14
    lea     288(%rsp), %r13
    SET_ONE %r13, 0
    ZERO    %r13, 48, 48
    SET_ONE %r13, 96
    ZERO    %r13, 144, 144
    xor     %ecx, %ecx
81: mov     (%r13,%rcx), %rax
    mov     (%rsp,%rcx), %rdx
    xor     %rax, %rdx
    and     %r15, %rdx
    xor     %rdx, %rax
    mov     HA_X(%rsp,%rcx), %rdx
    xor     %rax, %rdx
    and     %r14, %rdx
    xor     %rdx, %rax
    mov     (%rbx,%rcx), %rdx
    xor     %rax, %rdx
    and     %r11, %rdx
    xor     %rdx, %rax
    mov     (%rbp,%rcx), %rdx
    xor     %rax, %rdx
    and     %r10, %rdx
    xor     %rdx, %rax
    mov     %rax, (%r12,%rcx)
    add     $8, %rcx
    cmp     $288, %rcx
    jne     81b
    xor     %eax, %eax
    LEAVE   HA_SIZE
END_FUNCTION crypto_bls_g2_add

    /* Retain the linked layout of subsequent routines and constants. */
    .fill 1440, 1, 0x90

/* Preserve the linked layout of the following verified routines. */
    .p2align 4
    .space 405, 0x90

/*
 * crypto_bls_g2_mul(point, scalar, result) -> status.
 * Run 256 double-and-add rounds, selecting the addend without branching
 * on the scalar. Use the output as the temporary for the doubled point.
 * The last addition canonicalizes the point at infinity.
 */
.set HM_ACC, 0
.set HM_P, 288
.set HM_SIZE, 584
LOCAL_FUNCTION crypto_bls_g2_mul
    ENTER   HM_SIZE
    mov     %rdx, %rbx
    mov     %rdi, %rbp
    mov     %rsi, %r13
    SET_ONE %rsp, HM_ACC
    ZERO    %rsp, HM_ACC + 48, 48
    SET_ONE %rsp, HM_ACC + 96
    ZERO    %rsp, HM_ACC + 144, 144
    mov     $255, %r12d
1:  C2      crypto_bls_g2_double, %rsp, HM_ACC, %rbx, 0
    SET_ONE %rsp, HM_P
    ZERO    %rsp, HM_P + 48, 48
    SET_ONE %rsp, HM_P + 96
    ZERO    %rsp, HM_P + 144, 144
    mov     %r12, %rcx
    shr     $6, %rcx
    mov     (%r13,%rcx,8), %rax
    mov     %r12, %rcx
    shr     %cl, %rax
    and     $1, %rax
    neg     %rax
    xor     %r8d, %r8d
2:  mov     HM_P(%rsp,%r8), %rdx
    mov     (%rbp,%r8), %rcx
    xor     %rdx, %rcx
    and     %rax, %rcx
    xor     %rcx, %rdx
    mov     %rdx, HM_P(%rsp,%r8)
    add     $8, %r8
    cmp     $288, %r8
    jne     2b
    C3      crypto_bls_g2_add, %rbx, 0, %rsp, HM_P, %rsp, HM_ACC
    sub     $1, %r12
    jns     1b
    SET_ONE %rsp, HM_P
    ZERO    %rsp, HM_P + 48, 48
    SET_ONE %rsp, HM_P + 96
    ZERO    %rsp, HM_P + 144, 144
    C3      crypto_bls_g2_add, %rsp, HM_ACC, %rsp, HM_P, %rbx, 0
    xor     %eax, %eax
    LEAVE   HM_SIZE
END_FUNCTION crypto_bls_g2_mul
    /* Preserve the offsets of the linked field routines. */
    .fill 889, 1, 0x90

/* crypto_bls_g2_affine(point, xy): x = X / Z^2, y = Y / Z^3 (G2.toAffine); 0 and 0 at infinity. */
.set HF_ZI, 0
.set HF_ZI2, 96
.set HF_ZI3, 192
.set HF_SIZE, 296
LOCAL_FUNCTION crypto_bls_g2_affine
    ENTER   HF_SIZE
    mov     %rsi, %rbx
    mov     %rdi, %rbp
    C2      crypto_bls_fp2_inverse, %rbp, 192, %rsp, HF_ZI
    F2SQR   %rsp, HF_ZI2, %rsp, HF_ZI
    F2MUL   %rsp, HF_ZI3, %rsp, HF_ZI2, %rsp, HF_ZI
    F2MUL_TMP HF_ZI, %rbx, 0, %rbp, 0, %rsp, HF_ZI2
    F2MUL_TMP HF_ZI, %rbx, 96, %rbp, 96, %rsp, HF_ZI3
    xor     %eax, %eax
    LEAVE   HF_SIZE
END_FUNCTION crypto_bls_g2_affine
/* Preserve the layout of the independently checked linked routines after this function. */
    .space  0xe1

/*
 * crypto_bls_g2_in_subgroup(point, valid) -> status. For a point P of E2
 * the subgroup test is psi(P) + [|x|]P = O. Keep the positive multiple
 * and reuse the signed multiple's slot for psi(P). Test all 12 limbs of Z.
 */
LOCAL_FUNCTION crypto_bls_g2_in_subgroup
    ENTER   872
    mov     %rsi, %r13
    mov     %rsp, %rbx
    mov     %rdi, %rbp
    lea     288(%rsp), %r12
    C3      crypto_bls_g2_mul_neg_x, %rbp, 0, %r12, 0, %r12, 288
    C2      crypto_bls_psi, %rbp, 0, %r12, 288
    C3      crypto_bls_g2_add, %r12, 288, %r12, 0, %rbx, 0
    xor     %eax, %eax
    .irp    off, 192,200,208,216,224,232,240,248,256,264,272,280
    mov     \off(%rbx), %rcx
    or      %rcx, %rax
    .endr
    cmp     $1, %rax
    sbb     %rax, %rax
    and     $1, %rax
    mov     %rax, (%r13)
    xor     %eax, %eax
    LEAVE   872
END_FUNCTION crypto_bls_g2_in_subgroup
    /* Keep the following linked entries fixed outside the subgroup body. */
    .space  1023, 0x90

/*
 * crypto_bls_g2_uncompress(bytes, point) -> status: the point of a
 * compressed form (G2.uncompress), without the subgroup check.
 * CRYPTO_INVALID_ENCODING otherwise; nothing is written then.
 */
.set HU_X, 0
.set HU_Y, 96
.set HU_Z, 192
.set HU_RHS, 288
.set HU_BIT, 384
.set HU_SIZE, 408
LOCAL_FUNCTION crypto_bls_g2_uncompress
    ENTER   HU_SIZE
    mov     %rdi, %rbx
    mov     %rsi, %rbp
    movzbl  (%rbx), %r12d
    test    $0x80, %r12d
    jz      8f
    test    $0x40, %r12d
    jz      2f
    cmp     $0xC0, %r12d
    jne     8f
    TAIL_ZERO %rbx, 96
    jnz     8f
    SET_ONE %rbp, 0
    ZERO    %rbp, 48, 48
    SET_ONE %rbp, 96
    ZERO    %rbp, 144, 144
    jmp     9f
2:  COPY    %rsp, HU_RHS, %rbx, 0, 96
    andb    $0x1F, HU_RHS(%rsp)
    C2      crypto_bls_fp_from_bytes, %rsp, HU_RHS, %rsp, HU_X + 48
    test    %rax, %rax
    jnz     8f
    C2      crypto_bls_fp_from_bytes, %rsp, HU_RHS + 48, %rsp, HU_X
    test    %rax, %rax
    jnz     8f
    F2SQR   %rsp, HU_Z, %rsp, HU_X
    F2MUL   %rsp, HU_RHS, %rsp, HU_Z, %rsp, HU_X
    lea     HU_RHS(%rsp), %rdi
    lea     901f(%rip), %rsi
    lea     HU_Z(%rsp), %rdx
    call    crypto_bls_fp2_add
    C2      crypto_bls_fp2_sqrt, %rsp, HU_Z, %rsp, HU_Y
    test    %rax, %rax
    jnz     8f
    C2      crypto_bls_fp2_sign_bit, %rsp, HU_Y, %rsp, HU_BIT
    mov     %r12d, %eax
    shr     $5, %eax
    and     $1, %eax
    cmp     HU_BIT(%rsp), %rax
    je      3f
    C2      crypto_bls_fp2_neg_legacy, %rsp, HU_Y, %rsp, HU_Y
3:  SET_ONE %rsp, HU_Z
    ZERO    %rsp, HU_Z + 48, 48
    COPY    %rbp, 0, %rsp, HU_X, 288
9:  mov     $CRYPTO_OK, %eax
    LEAVE   HU_SIZE
8:  mov     $CRYPTO_INVALID_ENCODING, %eax
    LEAVE   HU_SIZE
END_FUNCTION crypto_bls_g2_uncompress

/* crypto_bls_g2_decode(bytes, point) -> status: G2.uncompress, then the subgroup check (decodeG2Export). */
.set HE_P, 0
.set HE_V, 288
.set HE_SIZE, 312
FUNCTION crypto_bls_g2_decode
    ENTER   HE_SIZE
    mov     %rdi, %rbx
    mov     %rsi, %rbp
    lea     HE_P(%rsp), %rsi
    call    crypto_bls_g2_uncompress
    test    %rax, %rax
    jnz     8f
    C2      crypto_bls_g2_in_subgroup, %rsp, HE_P, %rsp, HE_V
    cmpq    $0, HE_V(%rsp)
    je      8f
    COPY    %rbp, 0, %rsp, HE_P, 288
    mov     $CRYPTO_OK, %eax
    LEAVE   HE_SIZE
8:  mov     $CRYPTO_INVALID_ENCODING, %eax
    LEAVE   HE_SIZE
END_FUNCTION crypto_bls_g2_decode

/* crypto_bls_g2_compress(point, bytes) -> status: G2.compress. */
.set HC_XY, 0
.set HC_BIT, 192
.set HC_SIZE, 216
FUNCTION crypto_bls_g2_compress
    ENTER   HC_SIZE
    mov     %rdi, %rbx
    mov     %rsi, %rbp
    IS_ZERO %rbx, 192, 96
    mov     $0x80, %r12d
    mov     $0xC0, %eax
    cmove   %rax, %r12
    C2      crypto_bls_g2_affine, %rbx, 0, %rsp, HC_XY
    C2      crypto_bls_fp_to_bytes, %rsp, HC_XY + 48, %rbp, 0
    C2      crypto_bls_fp_to_bytes, %rsp, HC_XY, %rbp, 48
    C2      crypto_bls_fp2_sign_bit, %rsp, HC_XY + 96, %rsp, HC_BIT
    mov     HC_BIT(%rsp), %rax
    shl     $5, %eax
    or      %r12d, %eax
    or      %al, (%rbp)
    mov     $CRYPTO_OK, %eax
    LEAVE   HC_SIZE
END_FUNCTION crypto_bls_g2_compress

/* Keep the subsequent linked BLS entry addresses stable. */
.space 0x55

/* ---------------------------------------------------------------- Hash to G2 (HashToCurve.lean) */

/*
 * crypto_bls_xmd(message, dst, length, work, uniform): the first length
 * bytes of expand_message_xmd (expandMessageXmd), for length at most 8160,
 * written at uniform. work holds at least 360 + max(323 + count of
 * message, 17 + count of dst) bytes. Bytes are copied with rep movsb:
 * rcx bytes from rsi to rdi, which both end past the bytes.
 */
.set XW_B0, 0
.set XW_BI, 32
.set XW_DSTP, 64
.set XW_DPLEN, 328
.set XW_BUF, 336
.set XW_DATA, 360
/* SHA-256 of the nreg bytes of the BUF data of work r13, digest at r13 + dig. */
.macro XHASH nreg, dig
    lea     XW_BUF(%r13), %rdi
    lea     24(\nreg), %rax
    mov     %rax, (%rdi)                    /* size */
    movq    $24, 8(%rdi)                    /* offset */
    mov     \nreg, 16(%rdi)                 /* count */
    lea     \dig(%r13), %rsi
    CALL_GLOBAL crypto_sha256
.endm

.set XF_I, 0
.set XF_W, 8
.set XF_SIZE, 24
LOCAL_FUNCTION crypto_bls_xmd
    ENTER   XF_SIZE
    mov     %rdi, %rbx                      /* message */
    mov     %rsi, %rbp                      /* dst */
    mov     (%rdx), %r12                    /* length */
    mov     %rcx, %r13                      /* work */
    mov     %r8, %r14                       /* uniform */
    mov     8(%rbp), %r15                   /* dst offset, count */
    add     %rbp, %r15
    mov     16(%rbp), %r8
    cmp     $255, %r8
    jbe     1f
    lea     XW_DATA(%r13), %rdi             /* a long DST: SHA-256("H2C-OVERSIZE-DST-" || DST) */
    lea     930f(%rip), %rsi
    mov     $17, %ecx
    rep movsb
    mov     %r15, %rsi
    mov     %r8, %rcx
    rep movsb
    lea     17(%r8), %rdx
    XHASH   %rdx, XW_DSTP
    mov     $32, %r8d
    jmp     2f
1:  lea     XW_DSTP(%r13), %rdi
    mov     %r15, %rsi
    mov     %r8, %rcx
    rep movsb
2:  movb    %r8b, XW_DSTP(%r13,%r8)         /* DST' = DST || I2OSP(len(DST), 1) */
    add     $1, %r8
    mov     %r8, XW_DPLEN(%r13)
    /* b_0 = H(Z_pad || msg || I2OSP(length, 2) || I2OSP(0, 1) || DST') */
    ZERO    %r13, XW_DATA, 64
    lea     XW_DATA + 64(%r13), %rdi
    mov     8(%rbx), %rsi
    add     %rbx, %rsi
    mov     16(%rbx), %rcx
    rep movsb
    mov     %r12d, %eax
    shr     $8, %eax
    movb    %al, (%rdi)
    movb    %r12b, 1(%rdi)
    movb    $0, 2(%rdi)
    add     $3, %rdi
    lea     XW_DSTP(%r13), %rsi
    mov     XW_DPLEN(%r13), %rcx
    rep movsb
    lea     XW_DATA(%r13), %rax
    mov     %rdi, %rdx
    sub     %rax, %rdx
    XHASH   %rdx, XW_B0
    /* b_1 = H(b_0 || I2OSP(1, 1) || DST'); b_i = H((b_0 xor b_(i-1)) || I2OSP(i, 1) || DST') */
    COPY    %r13, XW_DATA, %r13, XW_B0, 32
    movq    $1, XF_I(%rsp)                  /* i */
    movq    $0, XF_W(%rsp)                  /* bytes written */
3:  lea     XW_DATA + 32(%r13), %rdi
    mov     XF_I(%rsp), %rax
    movb    %al, (%rdi)
    add     $1, %rdi
    lea     XW_DSTP(%r13), %rsi
    mov     XW_DPLEN(%r13), %rcx
    rep movsb
    lea     XW_DATA(%r13), %rax
    mov     %rdi, %rdx
    sub     %rax, %rdx
    XHASH   %rdx, XW_BI
    mov     %r12, %rcx                      /* copy min(32, length - written) bytes */
    sub     XF_W(%rsp), %rcx
    mov     $32, %eax
    cmp     %rax, %rcx
    cmova   %rax, %rcx
    mov     XF_W(%rsp), %rdi
    add     %r14, %rdi
    lea     XW_BI(%r13), %rsi
    add     %rcx, XF_W(%rsp)
    rep movsb
    cmp     %r12, XF_W(%rsp)
    jae     9f
    addq    $1, XF_I(%rsp)
    .irp off, 0, 8, 16, 24
    mov     XW_B0+\off(%r13), %rax
    xor     XW_BI+\off(%r13), %rax
    mov     %rax, XW_DATA+\off(%r13)
    .endr
    jmp     3b
9:  mov     $CRYPTO_OK, %eax
    LEAVE   XF_SIZE
END_FUNCTION crypto_bls_xmd

/*
 * crypto_bls_fp_from_bytes64(bytes, result) -> CRYPTO_OK: the 64 big-endian bytes, a
 * number n below 2^512, as n mod p in Montgomery form (fpFromBytesL).
 * n = hi 2^384 + lo: result = lo * R^2 / R + hi * R^3 / R, with R = 2^384.
 */
.set F64_LO, 0
.set F64_HI, 48
.set F64_A, 96
.set F64_SIZE, 152
LOCAL_FUNCTION crypto_bls_fp_from_bytes64
    ENTER   F64_SIZE
    mov     %rsi, %rbx
    .irp i, 0, 1, 2, 3, 4, 5
    mov     56-8*\i(%rdi), %rax             /* lo: bytes 16 to 63, least significant last */
    bswap   %rax
    mov     %rax, F64_LO+8*\i(%rsp)
    .endr
    mov     8(%rdi), %rax                   /* hi: bytes 0 to 15 */
    bswap   %rax
    mov     %rax, F64_HI(%rsp)
    mov     (%rdi), %rax
    bswap   %rax
    mov     %rax, F64_HI+8(%rsp)
    ZERO    %rsp, F64_HI + 16, 32
    lea     F64_A(%rsp), %rdx
    lea     F64_LO(%rsp), %rdi
    lea     900f+BLS_FP_RECORD_R2(%rip), %rsi
    call    crypto_bls_fp_mul_standard
    lea     F64_LO(%rsp), %rdx
    lea     F64_HI(%rsp), %rdi
    lea     925f(%rip), %rsi
    call    crypto_bls_fp_mul_standard
    C3      crypto_bls_fp_add_standard, %rsp, F64_A, %rsp, F64_LO, %rbx, 0
    LEAVE   F64_SIZE
END_FUNCTION crypto_bls_fp_from_bytes64

/*
 * crypto_bls_fp2_sgn0(a, bit): sgn0 of RFC 9380 section 4.1 for Fp2
 * (sgn0Fp2): s0 or (c0 = 0 and s1), with si the parity of ci, as the u64 1 or 0.
 * The second field canonicalization supplies the CRYPTO_OK return status.
 */
.set SG_C, 0
.set SG_SIZE, 56
LOCAL_FUNCTION crypto_bls_fp2_sgn0
    ENTER   SG_SIZE
    mov     %rsi, %rbx
    mov     %rdi, %rbp
    C2      crypto_bls_fp_canonical, %rbp, 0, %rsp, SG_C
    mov     SG_C(%rsp), %r12
    and     $1, %r12d                       /* s0 */
    IS_ZERO %rsp, SG_C, 48
    setz    %al
    movzbl  %al, %r13d                      /* z0 */
    C2      crypto_bls_fp_canonical, %rbp, 48, %rsp, SG_C
    mov     SG_C(%rsp), %rcx
    and     %r13, %rcx                      /* z0 and s1 */
    or      %r12, %rcx
    mov     %rcx, (%rbx)
    LEAVE   SG_SIZE
END_FUNCTION crypto_bls_fp2_sgn0

/*
 * crypto_bls_simple_swu(xy, u) -> status: the point (x, y) of E2' for u, by
 * the steps of simpleSwu (RFC 9380 section 6.6.2). CRYPTO_INVALID_ENCODING
 * when neither g(x1) nor g(x2) is a square, which the RFC excludes.
 */
.set SW_U2, 0
.set SW_ZU2, 96
.set SW_DEN, 192
.set SW_X1, 288
.set SW_GX, 384
.set SW_X, 480
.set SW_Y, 576
.set SW_T, 672
.set SW_S, 768
.set SW_BIT, 864
.set SW_SIZE, 888
LOCAL_FUNCTION crypto_bls_simple_swu
    ENTER   SW_SIZE
    mov     %rdi, %rbx
    mov     %rsi, %rbp
    lea     910f(%rip), %r12                /* A', then B', then Z */
    F2SQR   %rsp, SW_U2, %rbp, 0   /* u2 = u u */
    F2MUL   %rsp, SW_ZU2, %r12, 192, %rsp, SW_U2    /* zu2 = Z u2 */
    F2SQR   %rsp, SW_DEN, %rsp, SW_ZU2
    F2ADD   %rsp, SW_DEN, %rsp, SW_DEN, %rsp, SW_ZU2
    IS_ZERO %rsp, SW_DEN, 96
    jnz     1f
    F2MUL   %rsp, SW_T, %r12, 192, %r12, 0  /* x1 = B' / (Z A') */
    C2      crypto_bls_fp2_inverse, %rsp, SW_T, %rsp, SW_S
    F2MUL   %rsp, SW_X1, %r12, 96, %rsp, SW_GX
    jmp     2f
1:  C2      crypto_bls_fp2_neg, %r12, 96, %rsp, SW_GX   /* x1 = (-B' / A') (1 + 1 / denom) */
    C2      crypto_bls_fp2_inverse, %r12, 0, %rsp, SW_T
    F2MUL   %rsp, SW_S, %rsp, SW_GX, %rsp, SW_T
    C2      crypto_bls_fp2_inverse, %rsp, SW_DEN, %rsp, SW_T
    lea     SW_T(%rsp), %rdi
    lea     SW_T(%rsp), %rsi
    lea     900f+BLS_FP_RECORD_ONE(%rip), %rdx
    call    crypto_bls_fp_add               /* 1 + c0; c1 unchanged */
    F2MUL   %rsp, SW_X1, %rsp, SW_S, %rsp, SW_T
2:  COPY    %rsp, SW_X, %rsp, SW_X1, 96
    C2      crypto_bls_swu_g, %rsp, SW_X, %rsp, SW_GX  /* gx1 = x1^3 + A' x1 + B' */
    C2      crypto_bls_fp2_sqrt, %rsp, SW_GX, %rsp, SW_Y
    test    %rax, %rax
    jz      3f
    F2MUL   %rsp, SW_X, %rsp, SW_ZU2, %rsp, SW_X1      /* x2 = zu2 x1 */
    C2      crypto_bls_swu_g, %rsp, SW_X, %rsp, SW_GX
    C2      crypto_bls_fp2_sqrt, %rsp, SW_GX, %rsp, SW_Y
    test    %rax, %rax
    jnz     8f
3:  C2      crypto_bls_fp2_sgn0, %rbp, 0, %rsp, SW_BIT
    C2      crypto_bls_fp2_sgn0, %rsp, SW_Y, %rsp, SW_BIT + 8
    mov     SW_BIT(%rsp), %rax
    cmp     SW_BIT+8(%rsp), %rax
    je      4f
    C2      crypto_bls_fp2_neg_legacy, %rsp, SW_Y, %rsp, SW_Y
4:  COPY    %rbx, 0, %rsp, SW_X, 192
    mov     $CRYPTO_OK, %eax
    LEAVE   SW_SIZE
8:  mov     $CRYPTO_INVALID_ENCODING, %eax
    LEAVE   SW_SIZE
END_FUNCTION crypto_bls_simple_swu

/* crypto_bls_swu_g(x, result) -> CRYPTO_OK: x^3 + A' x + B' on E2'. */
.set SV_T, 0
.set SV_U, 96
.set SV_SIZE, 200
LOCAL_FUNCTION crypto_bls_swu_g
    ENTER   SV_SIZE
    mov     %rsi, %rbx
    mov     %rdi, %rbp
    lea     910f(%rip), %r12
    /* Use disjoint temporaries for the square, cube, linear term and sum. */
    mov     %rbp, %rdi
    mov     %rbp, %rsi
    mov     %rsp, %rdx
    call    crypto_bls_fp2_mul
    mov     %rsp, %rdi
    mov     %rbp, %rsi
    mov     %rbx, %rdx
    call    crypto_bls_fp2_mul
    mov     %r12, %rdi
    mov     %rbp, %rsi
    mov     %rsp, %rdx
    call    crypto_bls_fp2_mul
    mov     %rbx, %rdi
    mov     %rsp, %rsi
    lea     SV_U(%rsp), %rdx
    call    crypto_bls_fp2_add
    lea     SV_U(%rsp), %rdi
    lea     96(%r12), %rsi
    mov     %rbx, %rdx
    call    crypto_bls_fp2_add
    xor     %eax, %eax
    LEAVE   SV_SIZE
END_FUNCTION crypto_bls_swu_g

/*
 * crypto_bls_iso_map_g2(xy, point) -> CRYPTO_OK: the 3-isogeny of RFC 9380 appendix E.3
 * (isoMapG2): (x_num / x_den, y' y_num / y_den, 1), or the point at
 * infinity when a denominator is 0.
 */
.set IM_SIZE, 488
LOCAL_FUNCTION crypto_bls_iso_map_g2
    ENTER   IM_SIZE
    mov     %rsi, %rbx
    mov     %rdi, %rbp
    lea     913f(%rip), %r12
    /* Share x^2 and x^3 between all four polynomials. */
    C2      crypto_bls_fp2_square, %rbp, 0, %rsp, 0
    C3      crypto_bls_fp2_mul, %rsp, 0, %rbp, 0, %rsp, 96
    /* x numerator */
    C3      crypto_bls_fp2_mul, %r12, 288, %rsp, 96, %rsp, 192
    C3      crypto_bls_fp2_mul, %r12, 192, %rsp, 0, %rbx, 96
    C3      crypto_bls_fp2_add, %rsp, 192, %rbx, 96, %rbx, 192
    C3      crypto_bls_fp2_mul, %r12, 96, %rbp, 0, %rbx, 96
    C3      crypto_bls_fp2_add, %rbx, 192, %rbx, 96, %rbx, 0
    C3      crypto_bls_fp2_add, %rbx, 0, %r12, 0, %rsp, 192
    /* x denominator */
    C3      crypto_bls_fp2_mul, %r12, 480, %rbp, 0, %rbx, 96
    C3      crypto_bls_fp2_add, %rsp, 0, %rbx, 96, %rbx, 0
    C3      crypto_bls_fp2_add, %rbx, 0, %r12, 384, %rsp, 288
    /* y numerator */
    C3      crypto_bls_fp2_mul, %r12, 864, %rsp, 96, %rsp, 384
    C3      crypto_bls_fp2_mul, %r12, 768, %rsp, 0, %rbx, 96
    C3      crypto_bls_fp2_add, %rsp, 384, %rbx, 96, %rbx, 192
    C3      crypto_bls_fp2_mul, %r12, 672, %rbp, 0, %rbx, 96
    C3      crypto_bls_fp2_add, %rbx, 192, %rbx, 96, %rbx, 0
    C3      crypto_bls_fp2_add, %rbx, 0, %r12, 576, %rsp, 384
    /* y denominator, with k41 = 3 k20 */
    C3      crypto_bls_fp2_mul, %r12, 1152, %rsp, 0, %rbx, 96
    C3      crypto_bls_fp2_add, %rsp, 96, %rbx, 96, %rbx, 192
    C3      crypto_bls_fp2_add, %r12, 384, %r12, 384, %rbx, 0
    C3      crypto_bls_fp2_add, %rbx, 0, %r12, 384, %rbx, 96
    C3      crypto_bls_fp2_mul, %rbx, 96, %rbp, 0, %rsp, 0
    C3      crypto_bls_fp2_add, %rbx, 192, %rsp, 0, %rbx, 96
    C3      crypto_bls_fp2_add, %rbx, 96, %r12, 960, %rbx, 0
    /* One inversion for both fractions. Z is one when both denominators are nonzero. */
    C3      crypto_bls_fp2_mul, %rsp, 288, %rbx, 0, %rsp, 0
    C2      crypto_bls_fp2_inverse, %rsp, 0, %rsp, 96
    C3      crypto_bls_fp2_mul, %rsp, 0, %rsp, 96, %rbx, 192
    /* 1 - Z adds one to both coordinates at infinity. */
    C3      crypto_bls_fp2_sub, %r12, 1056, %rbx, 192, %rsp, 0
    /* Recover y and x from the common reciprocal. */
    C3      crypto_bls_fp2_mul, %rbp, 96, %rsp, 384, %rbx, 96
    C3      crypto_bls_fp2_mul, %rsp, 288, %rbx, 96, %rsp, 384
    C3      crypto_bls_fp2_mul, %rsp, 384, %rsp, 96, %rsp, 288
    C3      crypto_bls_fp2_mul, %rsp, 192, %rbx, 0, %rbx, 96
    C3      crypto_bls_fp2_mul, %rbx, 96, %rsp, 96, %rsp, 192
    C3      crypto_bls_fp2_add, %rsp, 192, %rsp, 0, %rbx, 0
    C3      crypto_bls_fp2_add, %rsp, 288, %rsp, 0, %rbx, 96
    xor     %eax, %eax
    LEAVE   IM_SIZE
END_FUNCTION crypto_bls_iso_map_g2
    /* Preserve the following linked entry addresses. */
    .rept   576
    nop
    .endr

/*
 * crypto_bls_psi(point, result) -> status: compute the affine endomorphism
 * candidate in scratch, then select it or the original point with a fixed
 * traversal. A zero Z preserves the whole original representation.
 */
.set PS_XY, 0
.set PS_T, 192
.set PS_SIZE, 296
LOCAL_FUNCTION crypto_bls_psi
80:
    ENTER   PS_SIZE
    mov     %rdi, %rbp
    mov     %rsi, %rbx
    xor     %r13d, %r13d
    IS_ZERO %rbp, 192, 96
    setne   %r13b
    neg     %r13

    C2      crypto_bls_g2_affine, %rbp, 0, %rsp, PS_XY
    lea     907f(%rip), %r12
    COPY    %rsp, PS_T, %rsp, PS_XY, 48
    C2      crypto_bls_fp_neg, %rsp, PS_XY + 48, %rsp, PS_T + 48
    F2MUL   %rsp, PS_XY, %r12, 0, %rsp, PS_T
    COPY    %rsp, PS_T, %rsp, PS_XY + 96, 48
    C2      crypto_bls_fp_neg, %rsp, PS_XY + 144, %rsp, PS_T + 48
    F2MUL   %rsp, PS_XY + 96, %r12, 96, %rsp, PS_T
    SET_ONE %rsp, PS_T
    ZERO    %rsp, PS_T + 48, 48

    mov     %rbp, %rsi
    mov     %rsp, %rdi
    mov     %rbx, %r8
    mov     $36, %ecx
81:
    mov     (%rsi), %rax
    mov     (%rdi), %rdx
    xor     %rax, %rdx
    and     %r13, %rdx
    xor     %rdx, %rax
    mov     %rax, (%r8)
    lea     8(%rsi), %rsi
    lea     8(%rdi), %rdi
    lea     8(%r8), %r8
    dec     %ecx
    jnz     81b
    xor     %eax, %eax
    LEAVE   PS_SIZE
END_FUNCTION crypto_bls_psi
    .space  0x440 - (. - 80b), 0x90

/*
 * crypto_bls_psi2(point) -> status: normalize finite points while keeping all
 * three coordinates at infinity. Once the affine child and zero mask have
 * consumed the input, use Z as an exclusive temporary for each result.
 */
.set P2_XY, 0
.set P2_SIZE, 200
.set P2_SELECT_COUNT, 12
.macro P2_SELECT
    lea     192(%rbx), %rsi
    mov     $P2_SELECT_COUNT, %ecx
81:
    mov     (%rdi), %rax
    mov     (%rsi), %rdx
    xor     %rax, %rdx
    and     %r12, %rdx
    xor     %rdx, %rax
    mov     %rax, (%rdi)
    lea     8(%rsi), %rsi
    lea     8(%rdi), %rdi
    dec     %ecx
    jnz     81b
.endm
LOCAL_FUNCTION crypto_bls_psi2
80:
    ENTER   P2_SIZE
    mov     %rdi, %rbx
    xor     %r12d, %r12d
    IS_ZERO %rbx, 192, 96
    setne   %r12b
    neg     %r12

    C2      crypto_bls_g2_affine, %rbx, 0, %rsp, P2_XY
    lea     P2_XY(%rsp), %rdi
    lea     908f(%rip), %rsi
    lea     192(%rbx), %rdx
    call    crypto_bls_fp2_mul_fp
    mov     %rbx, %rdi
    P2_SELECT

    C2      crypto_bls_fp2_neg, %rsp, P2_XY + 96, %rbx, 192
    lea     96(%rbx), %rdi
    P2_SELECT

    lea     900f+BLS_FP_RECORD_ONE(%rip), %rcx
    lea     192(%rbx), %rdx
    .irp i, 0, 8, 16, 24, 32, 40
    mov     \i(%rcx), %rax
    and     %r12, %rax
    mov     %rax, \i(%rdx)
    .endr
    ZERO    %rbx, 240, 48
    xor     %eax, %eax
    LEAVE   P2_SIZE
END_FUNCTION crypto_bls_psi2
    /* Keep the following functions and their linked constants at the same offsets. */
    .space  0x33d - (. - 80b), 0x90
.purgem P2_SELECT

/* crypto_bls_g2_mul_neg_x(point, positive, result) -> status: |x| * point and x * point, with the negative BLS parameter x = -|x| (mulNegX). */
LOCAL_FUNCTION crypto_bls_g2_mul_neg_x
    ENTER   8
    mov     %rsi, %rbx
    mov     %rdx, %rbp
    lea     926f(%rip), %rsi
    mov     %rbx, %rdx
    call    crypto_bls_g2_mul
    mov     %rbx, %rdi
    mov     %rbp, %rsi
    call    crypto_bls_g2_neg
    LEAVE   8
END_FUNCTION crypto_bls_g2_mul_neg_x

/*
 * crypto_bls_clear_cofactor(point, work, result) -> status: clear_cofactor of RFC 9380
 * appendix G.3 (clearCofactor). work holds five 288-byte points.
 * The caller lends a separate result.
 */
.set CC_T1, 0
.set CC_T2, 288
.set CC_T3, 576
.set CC_T4, 864
.set CC_T5, 1152
LOCAL_FUNCTION crypto_bls_clear_cofactor
    ENTER   8
    mov     %rdx, %rbx
    mov     %rdi, %rbp
    mov     %rsi, %r12
    C3      crypto_bls_g2_mul_neg_x, %rbp, 0, %rbx, 0, %r12, CC_T1   /* t1 = x P, retain -t1 in result */
    C2      crypto_bls_psi, %rbp, 0, %r12, CC_T2            /* t2 = psi(P) */
    C2      crypto_bls_g2_double, %rbp, 0, %r12, CC_T3      /* t3 = psi2(2 P) */
    /* Psi2 borrows only t3. */
    lea     CC_T3(%r12), %rdi
    call    crypto_bls_psi2
    C2      crypto_bls_g2_neg, %r12, CC_T2, %r12, CC_T4    /* t5 = t3 - t2 */
    C3      crypto_bls_g2_add, %r12, CC_T3, %r12, CC_T4, %r12, CC_T5
    C3      crypto_bls_g2_add, %r12, CC_T1, %r12, CC_T2, %r12, CC_T3   /* t3 = t1 + t2 */
    C3      crypto_bls_g2_mul_neg_x, %r12, CC_T3, %r12, CC_T1, %r12, CC_T4         /* t4 = x t3 */
    C3      crypto_bls_g2_add, %r12, CC_T5, %r12, CC_T4, %r12, CC_T2   /* t2 = t5 + t4 */
    C3      crypto_bls_g2_add, %r12, CC_T2, %rbx, 0, %r12, CC_T3
    C2      crypto_bls_g2_neg, %rbp, 0, %r12, CC_T4    /* result = t3 - P */
    C3      crypto_bls_g2_add, %r12, CC_T3, %r12, CC_T4, %rbx, 0
    xor     %eax, %eax
    LEAVE   8
END_FUNCTION crypto_bls_clear_cofactor
    /* Keep subsequent functions at the same offsets with padding outside the body. */
    .space  8, 0x90

/*
 * crypto_bls_hash_to_g2_point(message, dst, work, point): hashToG2 into a
 * point of G2. work holds the H2C work area of include/bls12381.inc.
 */
.set HW_U, 0
.set HW_U0, 256
.set HW_U1, 352
.set HW_XY0, 448
.set HW_XY1, 640
.set HW_Q0, 832
.set HW_Q1, 1120
.set HW_LEN, 1408
.set HW_P, 1416
.set HW_CC, 1704
.set HW_XMD, 2856
LOCAL_FUNCTION crypto_bls_hash_to_g2_point
    ENTER   8
    mov     %rdi, %rbx
    mov     %rsi, %rbp
    mov     %rdx, %r12                      /* work */
    mov     %rcx, %r13                      /* point */
    movq    $256, HW_LEN(%r12)
    mov     %rbx, %rdi                      /* uniform = expand_message_xmd(msg, DST, 256) */
    mov     %rbp, %rsi
    lea     HW_LEN(%r12), %rdx
    lea     HW_XMD(%r12), %rcx
    lea     HW_U(%r12), %r8
    call    crypto_bls_xmd
    C2      crypto_bls_fp_from_bytes64, %r12, HW_U, %r12, HW_U0       /* hash_to_field: u0, u1 */
    C2      crypto_bls_fp_from_bytes64, %r12, HW_U + 64, %r12, HW_U0 + 48
    C2      crypto_bls_fp_from_bytes64, %r12, HW_U + 128, %r12, HW_U1
    C2      crypto_bls_fp_from_bytes64, %r12, HW_U + 192, %r12, HW_U1 + 48
    C2      crypto_bls_simple_swu, %r12, HW_XY0, %r12, HW_U0
    test    %rax, %rax
    jnz     9f
    C2      crypto_bls_simple_swu, %r12, HW_XY1, %r12, HW_U1
    test    %rax, %rax
    jnz     9f
    C2      crypto_bls_iso_map_g2, %r12, HW_XY0, %r12, HW_Q0
    C2      crypto_bls_iso_map_g2, %r12, HW_XY1, %r12, HW_Q1
    C3      crypto_bls_g2_add, %r12, HW_Q0, %r12, HW_Q1, %r12, HW_XY0
    C3      crypto_bls_clear_cofactor, %r12, HW_XY0, %r12, HW_CC, %r13, 0
    mov     $CRYPTO_OK, %eax
9:  LEAVE   8
END_FUNCTION crypto_bls_hash_to_g2_point

/*
 * crypto_bls_expand_message_xmd(message, dst, length, scratch, uniform) ->
 * status: checks length, scratch and uniform, then crypto_bls_xmd.
 */
FUNCTION crypto_bls_expand_message_xmd
    ENTER   8
    mov     %rdi, %rbx
    mov     %rsi, %rbp
    mov     %rdx, %r12
    mov     %rcx, %r13
    mov     %r8, %r14
    mov     (%r12), %r15                    /* length */
    cmp     $CRYPTO_BLS_XMD_MAX_LENGTH, %r15
    ja      7f
    mov     CRYPTO_BYTES_COUNT(%rbx), %rax  /* scratch: CRYPTO_BLS_H2C_SCRATCH + message + dst */
    add     CRYPTO_BYTES_COUNT(%rbp), %rax
    add     $CRYPTO_BLS_H2C_SCRATCH, %rax
    cmp     %rax, (%r13)
    jb      8f
    lea     CRYPTO_BYTES_FIXED(%r15), %rax  /* uniform: 24 + length */
    cmp     %rax, (%r14)
    jb      8f
    mov     %rbx, %rdi
    mov     %rbp, %rsi
    mov     %r12, %rdx
    lea     8(%r13), %rcx
    lea     CRYPTO_BYTES_FIXED(%r14), %r8
    call    crypto_bls_xmd
    movq    $CRYPTO_BYTES_FIXED, CRYPTO_BYTES_OFFSET(%r14)
    mov     %r15, CRYPTO_BYTES_COUNT(%r14)
    mov     $CRYPTO_OK, %eax
    LEAVE   8
7:  mov     $CRYPTO_BLS_XMD_LENGTH, %eax
    LEAVE   8
8:  mov     $CRYPTO_BUFFER_TOO_SMALL, %eax
    LEAVE   8
END_FUNCTION crypto_bls_expand_message_xmd

/*
 * crypto_bls_hash_to_g2(message, dst, scratch, point) -> status: checks
 * scratch, hashes, and writes the affine coordinates (hashToG2Export).
 */
.set HG_XY, 0
.set HG_SIZE, 200
FUNCTION crypto_bls_hash_to_g2
    ENTER   HG_SIZE
    mov     %rdi, %rbx
    mov     %rsi, %rbp
    mov     %rdx, %r12
    mov     %rcx, %r13
    mov     CRYPTO_BYTES_COUNT(%rbx), %rax
    add     CRYPTO_BYTES_COUNT(%rbp), %rax
    add     $CRYPTO_BLS_H2C_SCRATCH, %rax
    cmp     %rax, (%r12)
    jb      8f
    lea     8(%r12), %r14                   /* work */
    mov     %rbx, %rdi
    mov     %rbp, %rsi
    mov     %r14, %rdx
    lea     HW_P(%r14), %rcx
    call    crypto_bls_hash_to_g2_point
    test    %rax, %rax
    jnz     9f
    IS_ZERO %r14, HW_P + 192, 96
    jz      7f
    C2      crypto_bls_g2_affine, %r14, HW_P, %rsp, HG_XY
    C2      crypto_bls_fp_to_bytes, %rsp, HG_XY, %r13, 0
    C2      crypto_bls_fp_to_bytes, %rsp, HG_XY + 48, %r13, 48
    C2      crypto_bls_fp_to_bytes, %rsp, HG_XY + 96, %r13, 96
    C2      crypto_bls_fp_to_bytes, %rsp, HG_XY + 144, %r13, 144
    mov     $CRYPTO_OK, %eax
9:  LEAVE   HG_SIZE
7:  mov     $CRYPTO_BLS_POINT_AT_INFINITY, %eax
    LEAVE   HG_SIZE
8:  mov     $CRYPTO_BUFFER_TOO_SMALL, %eax
    LEAVE   HG_SIZE
END_FUNCTION crypto_bls_hash_to_g2

/* ---------------------------------------------------------------- Signatures (Signatures.lean) */

/*
 * crypto_bls_secret_key(secret_key, scalar) -> status: the 32 big-endian
 * bytes as 4 little-endian limbs (SecretKey.fromBytes).
 * CRYPTO_INVALID_PRIVATE_KEY when the key is 0, or r or more; nothing is
 * written then.
 */
LOCAL_FUNCTION crypto_bls_secret_key
    UNWIND_END_PROLOGUE
    mov     24(%rdi), %rax
    bswap   %rax
    mov     16(%rdi), %rcx
    bswap   %rcx
    mov     8(%rdi), %rdx
    bswap   %rdx
    mov     (%rdi), %r8
    bswap   %r8
    mov     %rax, %r9
    or      %rcx, %r9
    or      %rdx, %r9
    or      %r8, %r9
    cmp     924f(%rip), %rax              /* below r? */
    mov     %rcx, %r10
    sbb     924f+8(%rip), %r10
    mov     %rdx, %r10
    sbb     924f+16(%rip), %r10
    mov     %r8, %r10
    sbb     924f+24(%rip), %r10
    sbb     %r10, %r10
    test    %r9, %r10                    /* accept iff nonzero and below r */
    jz      8f
    mov     %rax, (%rsi)
    mov     %rcx, 8(%rsi)
    mov     %rdx, 16(%rsi)
    mov     %r8, 24(%rsi)
    mov     $CRYPTO_OK, %eax
    ret
8:  mov     $CRYPTO_INVALID_PRIVATE_KEY, %eax
    ret
END_FUNCTION crypto_bls_secret_key

/* crypto_bls_sk_to_pk(secret_key, public_key) -> status: skToPk. */
.set SP_K, 0
.set SP_P, 32
.set SP_Q, 176
.set SP_SIZE, 328
FUNCTION crypto_bls_sk_to_pk
    ENTER   SP_SIZE
    mov     %rdi, %rbx
    mov     %rsi, %rbp
    mov     %rbx, %rdi
    lea     SP_K(%rsp), %rsi
    call    crypto_bls_secret_key
    test    %rax, %rax
    jnz     9f
    lea     904f(%rip), %r12                /* the generator of G1: (x, y, 1) */
    COPY    %rsp, SP_P, %r12, 0, 96
    SET_ONE %rsp, SP_P + 96
    C3      crypto_bls_g1_mul, %rsp, SP_P, %rsp, SP_K, %rsp, SP_Q
    G2      crypto_bls_g1_compress, %rsp, SP_Q, %rbp, 0
    mov     $CRYPTO_OK, %eax
9:  LEAVE   SP_SIZE
END_FUNCTION crypto_bls_sk_to_pk

/*
 * crypto_bls_sign(secret_key, message, scratch, signature) -> status: sign:
 * the compressed SK * H(message), H the hash to G2 under the DST.
 * scratch: Q at work + 0, the hash work at work + 288.
 */
.set SN_K, 0
.set SN_SIZE, 40
FUNCTION crypto_bls_sign
    ENTER   SN_SIZE
    mov     %rdi, %rbx
    mov     %rsi, %rbp
    mov     %rdx, %r12
    mov     %rcx, %r13
    mov     %rbx, %rdi
    lea     SN_K(%rsp), %rsi
    call    crypto_bls_secret_key
    test    %rax, %rax
    jnz     9f
    mov     CRYPTO_BYTES_COUNT(%rbp), %rax
    add     $CRYPTO_BLS_SCRATCH, %rax
    cmp     %rax, (%r12)
    jb      8f
    lea     8(%r12), %r14                   /* work */
    mov     %rbp, %rdi
    lea     931f(%rip), %rsi                /* the DST, as a ByteList */
    lea     288(%r14), %rdx
    mov     %r14, %rcx
    call    crypto_bls_hash_to_g2_point
    test    %rax, %rax
    jnz     9f
    mov     %r14, %rdi
    lea     SN_K(%rsp), %rsi
    lea     288(%r14), %rdx
    call    crypto_bls_g2_mul
    G2      crypto_bls_g2_compress, %r14, 288, %r13, 0
    mov     $CRYPTO_OK, %eax
9:  LEAVE   SN_SIZE
8:  mov     $CRYPTO_BUFFER_TOO_SMALL, %eax
    LEAVE   SN_SIZE
END_FUNCTION crypto_bls_sign

/*
 * crypto_bls_key_validate_point(public_key, point) -> status: G1.keyValidatePoint:
 * decompression, not the point at infinity, in the subgroup.
 * CRYPTO_INVALID_PUBLIC_KEY otherwise; nothing is written then.
 */
.set KV_P, 0
.set KV_V, 144
.set KV_SIZE, 168
LOCAL_FUNCTION crypto_bls_key_validate_point
    ENTER   KV_SIZE
    mov     %rdi, %rbx
    mov     %rsi, %rbp
    lea     KV_P(%rsp), %rsi
    call    crypto_bls_g1_uncompress
    test    %rax, %rax
    jnz     8f
    IS_ZERO %rsp, KV_P + 96, 48
    jz      8f
    C2      crypto_bls_g1_in_subgroup, %rsp, KV_P, %rsp, KV_V
    cmpq    $0, KV_V(%rsp)
    je      8f
    COPY    %rbp, 0, %rsp, KV_P, 144
    mov     $CRYPTO_OK, %eax
    LEAVE   KV_SIZE
8:  mov     $CRYPTO_INVALID_PUBLIC_KEY, %eax
    LEAVE   KV_SIZE
END_FUNCTION crypto_bls_key_validate_point

/* crypto_bls_key_validate(public_key, valid) -> status: keyValidate, as 1 or 0. */
.set KW_P, 0
.set KW_SIZE, 152
FUNCTION crypto_bls_key_validate
    ENTER   KW_SIZE
    mov     %rsi, %rbp
    lea     KW_P(%rsp), %rsi
    call    crypto_bls_key_validate_point
    cmp     $CRYPTO_OK, %rax
    sete    %al
    movzbl  %al, %eax
    mov     %rax, (%rbp)
    mov     $CRYPTO_OK, %eax
    LEAVE   KW_SIZE
END_FUNCTION crypto_bls_key_validate

/* crypto_bls_aggregate(signatures, signature) -> status: aggregate. */
.set AG_ACC, 0
.set AG_P, 288
.set AG_SIZE, 872
FUNCTION crypto_bls_aggregate
    ENTER   AG_SIZE
    mov     %rdi, %rbx
    mov     %rsi, %rbp
    mov     CRYPTO_BLS_LIST_OFFSET(%rbx), %r12
    mov     CRYPTO_BLS_LIST_COUNT(%rbx), %r13
    test    %r13, %r13
    jz      7f
    add     %rbx, %r12
    SET_ONE %rsp, AG_ACC                    /* the point at infinity */
    ZERO    %rsp, AG_ACC + 48, 48
    SET_ONE %rsp, AG_ACC + 96
    ZERO    %rsp, AG_ACC + 144, 144
    mov     %rsp, %r14
    lea     576(%rsp), %r15
1:  mov     %r12, %rdi
    lea     AG_P(%rsp), %rsi
    call    crypto_bls_g2_uncompress
    test    %rax, %rax
    jnz     8f
    C3      crypto_bls_g2_add, %r14, 0, %rsp, AG_P, %r15, 0
    xchg    %r14, %r15
    add     $96, %r12
    sub     $1, %r13
    jnz     1b
    G2      crypto_bls_g2_compress, %r14, 0, %rbp, 0
    mov     $CRYPTO_OK, %eax
    jmp       6f
7:  mov     $CRYPTO_EMPTY_LIST, %eax
    jmp       6f
8:  mov     $CRYPTO_INVALID_SIGNATURE, %eax
6:
    LEAVE   AG_SIZE
END_FUNCTION crypto_bls_aggregate
/* Keep subsequent linked entry addresses stable. */
.space 21

/*
 * crypto_bls_aggregate_keys(public_keys, point) -> status: the sum of the
 * keys, each through crypto_bls_key_validate_point, from the point at
 * infinity. CRYPTO_EMPTY_LIST or CRYPTO_INVALID_PUBLIC_KEY otherwise.
 */
.set AK_ACC, 0
.set AK_P, 144
.set AK_NEXT, 288
.set AK_SIZE, 440
LOCAL_FUNCTION crypto_bls_aggregate_keys
    ENTER   AK_SIZE
    mov     %rdi, %rbx
    mov     %rsi, %rbp
    mov     CRYPTO_BLS_LIST_OFFSET(%rbx), %r12
    mov     CRYPTO_BLS_LIST_COUNT(%rbx), %r13
    test    %r13, %r13
    jz      7f
    add     %rbx, %r12
    SET_ONE %rsp, AK_ACC
    SET_ONE %rsp, AK_ACC + 48
    ZERO    %rsp, AK_ACC + 96, 48
1:  mov     %r12, %rdi
    lea     AK_P(%rsp), %rsi
    call    crypto_bls_key_validate_point
    test    %rax, %rax
    jnz     9f
    C3      crypto_bls_g1_add_affine, %rsp, AK_ACC, %rsp, AK_P, %rsp, AK_NEXT  /* the key has Z = 1 */
    /* Copy the 18 disjoint limbs with explicit word accesses. */
    mov     $18, %ecx
91: mov     AK_NEXT-8(%rsp,%rcx,8), %rax
    mov     %rax, AK_ACC-8(%rsp,%rcx,8)
    sub     $1, %rcx
    jnz     91b
    add     $48, %r12
    sub     $1, %r13
    jnz     1b
    mov     %rsp, %rcx
    mov     %rbp, %rdx
    COPY_WORDS 144, %rax
    xor     %eax, %eax
9:  LEAVE   AK_SIZE
7:  mov     $CRYPTO_EMPTY_LIST, %eax
    jmp       9b
END_FUNCTION crypto_bls_aggregate_keys

/* crypto_bls_eth_aggregate_pubkeys(public_keys, public_key) -> status: ethAggregatePubkeys. */
.set EA_P, 0
.set EA_SIZE, 152
FUNCTION crypto_bls_eth_aggregate_pubkeys
    ENTER   EA_SIZE
    mov     %rsi, %rbp
    lea     EA_P(%rsp), %rsi
    call    crypto_bls_aggregate_keys
    test    %rax, %rax
    jnz     9f
    G2      crypto_bls_g1_compress, %rsp, EA_P, %rbp, 0
    mov     $CRYPTO_OK, %eax
9:  LEAVE   EA_SIZE
END_FUNCTION crypto_bls_eth_aggregate_pubkeys

/* ---------------------------------------------------------------- Fp6 (Fp6.lean) */

.macro F2NR ra, oa, rb, ob
    C2      crypto_bls_fp2_mul_nr_compat, \ra, \oa, \rb, \ob
.endm
.macro F6MUL ra, oa, rb, ob, rc, oc
    C3      crypto_bls_fp6_mul, \rb, \ob, \rc, \oc, \ra, \oa
.endm
.macro F6ADD ra, oa, rb, ob, rc, oc
    C3      crypto_bls_fp6_add, \rb, \ob, \rc, \oc, \ra, \oa
.endm
.macro F6SUB ra, oa, rb, ob, rc, oc
    C3      crypto_bls_fp6_sub, \rb, \ob, \rc, \oc, \ra, \oa
.endm
.macro F12MUL ra, oa, rb, ob, rc, oc
    C3      crypto_bls_fp12_mul, \rb, \ob, \rc, \oc, \ra, \oa
.endm

/* Reserved text extent preserves the linked layout of following entry points. */
    .p2align 4
    .zero   99

/* Preserve downstream linked images at the removed helper. */
    .space 191

/*
 * crypto_bls_fp6_mul(a, b, result): a * b (Fp6.mul): with t_i = a_i b_i,
 * c0 = xi ((a1 + a2)(b1 + b2) - t1 - t2) + t0, c1 = (a0 + a1)(b0 + b1) - t0
 * - t1 + xi t2, c2 = (a0 + a2)(b0 + b2) - t0 - t2 + t1. result may be a or b.
 */
.set M6_T0, 0
.set M6_T1, 96
.set M6_T2, 192
.set M6_S, 288
.set M6_U, 384
.set M6_SIZE, 488
LOCAL_FUNCTION crypto_bls_fp6_mul
    ENTER   M6_SIZE
    mov     %rdx, %rbx
    mov     %rdi, %rbp
    mov     %rsi, %r12
    /* Alternate destinations to keep every Fp2 result disjoint. */
    C3      crypto_bls_fp2_mul, %rbp, 0, %r12, 0, %rsp, M6_T0
    C3      crypto_bls_fp2_mul, %rbp, 96, %r12, 96, %rsp, M6_T1
    C3      crypto_bls_fp2_mul, %rbp, 192, %r12, 192, %rsp, M6_T2
    C3      crypto_bls_fp2_add, %rbp, 96, %rbp, 192, %rsp, M6_S
    C3      crypto_bls_fp2_add, %r12, 96, %r12, 192, %rsp, M6_U
    C3      crypto_bls_fp2_mul, %rsp, M6_S, %rsp, M6_U, %rbx, 0
    C3      crypto_bls_fp2_sub, %rbx, 0, %rsp, M6_T1, %rsp, M6_S
    C3      crypto_bls_fp2_sub, %rsp, M6_S, %rsp, M6_T2, %rbx, 0
    C2      crypto_bls_fp2_mul_nr, %rbx, 0, %rsp, M6_S
    C3      crypto_bls_fp2_add, %rsp, M6_S, %rsp, M6_T0, %rbx, 0
    C3      crypto_bls_fp2_add, %rbp, 0, %rbp, 96, %rsp, M6_S
    C3      crypto_bls_fp2_add, %r12, 0, %r12, 96, %rsp, M6_U
    C3      crypto_bls_fp2_mul, %rsp, M6_S, %rsp, M6_U, %rbx, 96
    C3      crypto_bls_fp2_sub, %rbx, 96, %rsp, M6_T0, %rsp, M6_U
    C3      crypto_bls_fp2_sub, %rsp, M6_U, %rsp, M6_T1, %rsp, M6_S
    C2      crypto_bls_fp2_mul_nr, %rsp, M6_T2, %rsp, M6_U
    C3      crypto_bls_fp2_add, %rsp, M6_S, %rsp, M6_U, %rbx, 96
    C3      crypto_bls_fp2_add, %rbp, 0, %rbp, 192, %rsp, M6_S
    C3      crypto_bls_fp2_add, %r12, 0, %r12, 192, %rsp, M6_U
    C3      crypto_bls_fp2_mul, %rsp, M6_S, %rsp, M6_U, %rbx, 192
    C3      crypto_bls_fp2_sub, %rbx, 192, %rsp, M6_T0, %rsp, M6_U
    C3      crypto_bls_fp2_sub, %rsp, M6_U, %rsp, M6_T2, %rsp, M6_S
    C3      crypto_bls_fp2_add, %rsp, M6_S, %rsp, M6_T1, %rbx, 192
    xor     %eax, %eax
    LEAVE   M6_SIZE
END_FUNCTION crypto_bls_fp6_mul
    /* Keep the subsequent linked routines at their original offsets. */
    .space 553

/* crypto_bls_fp6_mul_v(a, result): a v = (xi a2, a0, a1) (Fp6.mulByV). The buffers are disjoint. */
.set MV_T, 0
.set MV_SIZE, 104
LOCAL_FUNCTION crypto_bls_fp6_mul_v
    ENTER   MV_SIZE
    mov     %rsi, %rbx
    mov     %rdi, %rbp
    C2      crypto_bls_fp2_mul_nr, %rbp, 192, %rsp, MV_T
    COPY    %rbx, 192, %rbp, 96, 96, %r8
    COPY    %rbx, 96, %rbp, 0, 96, %r8
    COPY    %rbx, 0, %rsp, MV_T, 96, %r8
    LEAVE   MV_SIZE
END_FUNCTION crypto_bls_fp6_mul_v

/*
 * crypto_bls_fp6_inverse(a, result): 1 / a (Fp6.inverse): t0 = a0^2 - xi
 * a1 a2, t1 = xi a2^2 - a0 a1, t2 = a1^2 - a0 a2, det = a0 t0 + xi a2 t1 +
 * xi a1 t2, and (t0, t1, t2) / det. The result buffer is disjoint from a.
 */
.set N6_T0, 0
.set N6_T1, 96
.set N6_T2, 192
.set N6_D, 288
.set N6_U, 384
.set N6_SIZE, 488
LOCAL_FUNCTION crypto_bls_fp6_inverse
    ENTER   N6_SIZE
    mov     %rsi, %rbx
    mov     %rdi, %rbp
    /* Rotate the determinant through result[0] after its first write. */
    mov     %rbp, %rdi
    lea     N6_T2(%rsp), %rsi
    call    crypto_bls_fp2_square
    C3      crypto_bls_fp2_mul, %rbp, 96, %rbp, 192, %rsp, N6_D
    C2      crypto_bls_fp2_mul_nr, %rsp, N6_D, %rsp, N6_U
    C3      crypto_bls_fp2_sub, %rsp, N6_T2, %rsp, N6_U, %rsp, N6_T0
    C2      crypto_bls_fp2_square, %rbp, 192, %rsp, N6_T2
    C2      crypto_bls_fp2_mul_nr, %rsp, N6_T2, %rsp, N6_D
    mov     %rbp, %rdi
    lea     96(%rbp), %rsi
    lea     N6_U(%rsp), %rdx
    call    crypto_bls_fp2_mul
    C3      crypto_bls_fp2_sub, %rsp, N6_D, %rsp, N6_U, %rsp, N6_T1
    C2      crypto_bls_fp2_square, %rbp, 96, %rsp, N6_D
    C3      crypto_bls_fp2_mul, %rbp, 0, %rbp, 192, %rsp, N6_U
    C3      crypto_bls_fp2_sub, %rsp, N6_D, %rsp, N6_U, %rsp, N6_T2
    C3      crypto_bls_fp2_mul, %rbp, 0, %rsp, N6_T0, %rsp, N6_D
    C3      crypto_bls_fp2_mul, %rbp, 192, %rsp, N6_T1, %rbx, 0
    C2      crypto_bls_fp2_mul_nr, %rbx, 0, %rsp, N6_U
    C3      crypto_bls_fp2_add, %rsp, N6_D, %rsp, N6_U, %rbx, 0
    C3      crypto_bls_fp2_mul, %rbp, 96, %rsp, N6_T2, %rsp, N6_D
    C2      crypto_bls_fp2_mul_nr, %rsp, N6_D, %rsp, N6_U
    C3      crypto_bls_fp2_add, %rbx, 0, %rsp, N6_U, %rsp, N6_D
    C2      crypto_bls_fp2_inverse, %rsp, N6_D, %rsp, N6_U
    C3      crypto_bls_fp2_mul, %rsp, N6_T0, %rsp, N6_U, %rbx, 0
    C3      crypto_bls_fp2_mul, %rsp, N6_T1, %rsp, N6_U, %rbx, 96
    C3      crypto_bls_fp2_mul, %rsp, N6_T2, %rsp, N6_U, %rbx, 192
    xor     %eax, %eax
    LEAVE   N6_SIZE
END_FUNCTION crypto_bls_fp6_inverse
    .byte   0x90  /* Preserve the aligned layout of the following entries. */

/* ---------------------------------------------------------------- Fp12 (Fp12.lean) */

/*
 * crypto_bls_fp12_mul(a, b, result): a * b (Fp12.mul): t0 = a0 b0, t1 = a1
 * b1, c0 = t0 + v t1, c1 = (a0 + a1)(b0 + b1) - t0 - t1. The output is disjoint from both inputs.
 */
.set M12_T0, 0
.set M12_T1, 288
.set M12_SA, 576
.set M12_SB, 864
.set M12_SIZE, 1160
LOCAL_FUNCTION crypto_bls_fp12_mul
    ENTER   M12_SIZE
    mov     %rdx, %rbx
    mov     %rdi, %rbp
    mov     %rsi, %r12
    F6MUL   %rsp, M12_T0, %rbp, 0, %r12, 0
    F6MUL   %rsp, M12_T1, %rbp, 288, %r12, 288
    F6ADD   %rsp, M12_SA, %rbp, 0, %rbp, 288
    F6ADD   %rsp, M12_SB, %r12, 0, %r12, 288
    F6MUL   %rbx, 0, %rsp, M12_SA, %rsp, M12_SB
    F6SUB   %rsp, M12_SB, %rbx, 0, %rsp, M12_T0
    F6SUB   %rbx, 288, %rsp, M12_SB, %rsp, M12_T1
    C2      crypto_bls_fp6_mul_v, %rsp, M12_T1, %rsp, M12_SB
    F6ADD   %rbx, 0, %rsp, M12_T0, %rsp, M12_SB
    xor     %eax, %eax
    LEAVE   M12_SIZE
END_FUNCTION crypto_bls_fp12_mul
    .space 518  /* Preserve subsequent linked addresses. */
    .space 10

/* Keep the layout of the routines that followed the old conjugation location. */
    .space 565

/*
 * crypto_bls_fp12_inverse(a, result): (a0 / n, -a1 / n), n = a0^2 - v a1^2
 * (Fp12.inverse). The input and output are disjoint.
 */
.set N12_N, 0
.set N12_U, 288
.set N12_SIZE, 584
LOCAL_FUNCTION crypto_bls_fp12_inverse
    ENTER   N12_SIZE
    mov     %rsi, %rbx
    mov     %rdi, %rbp
    F6MUL   %rbx, 0, %rbp, 0, %rbp, 0
    F6MUL   %rbx, 288, %rbp, 288, %rbp, 288
    C2      crypto_bls_fp6_mul_v, %rbx, 288, %rsp, N12_U
    F6SUB   %rsp, N12_N, %rbx, 0, %rsp, N12_U
    C2      crypto_bls_fp6_inverse, %rsp, N12_N, %rsp, N12_U
    F6MUL   %rsp, N12_N, %rbp, 288, %rsp, N12_U
    C2      crypto_bls_fp6_neg, %rsp, N12_N, %rbx, 288
    F6MUL   %rbx, 0, %rbp, 0, %rsp, N12_U
    xor     %eax, %eax
    LEAVE   N12_SIZE
END_FUNCTION crypto_bls_fp12_inverse
    .space 2  /* Keep following code at its linked offsets. */

/*
 * crypto_bls_fp12_frobenius(a, result) -> status. Multiply the conjugate
 * of each coefficient of w^k by g^k in a separate result buffer. The final
 * Fp2 product returns zero, which the loop test and epilogue preserve.
 */
.set FR_T, 0
.set FR_SIZE, 104
LOCAL_FUNCTION crypto_bls_fp12_frobenius
    ENTER   FR_SIZE
    mov     %rsi, %rbx
    mov     %rdi, %rbp
    lea     909f(%rip), %r12                /* g^0, ..., g^5 */
    xor     %r13d, %r13d                    /* component: offset in a, then power of g */
1:  lea     932f(%rip), %rax
    movzwl  (%rax,%r13,4), %r14d            /* offset of a_k in a */
    movzwl  2(%rax,%r13,4), %r15d           /* k */
    lea     (%rbp,%r14), %r8                /* conj: c0, then -c1 */
    COPY    %rsp, FR_T, %r8, 0, 48
    lea     48(%rbp,%r14), %rdi
    lea     FR_T + 48(%rsp), %rsi
    call    crypto_bls_fp_neg
    imul    $96, %r15, %rsi
    add     %r12, %rsi
    lea     (%rbx,%r14), %rdx
    lea     FR_T(%rsp), %rdi
    call    crypto_bls_fp2_mul
    add     $1, %r13
    cmp     $6, %r13
    jb      1b
    LEAVE   FR_SIZE
END_FUNCTION crypto_bls_fp12_frobenius

/*
 * crypto_bls_fp12_cyclotomic_square(a, result) -> status: a^2 for a in the cyclotomic
 * subgroup (Granger and Scott). With a = (r0, r4, r3) + (r2, r1, r5) w:
 * (t0, t1), (t2, t3), (t4, t5) are the squares of r0 + r1 y, r2 + r3 y and
 * r4 + r5 y with y^2 = xi: t = a0 b, a0^2 + xi b^2 = (a0 + b)(xi b + a0) - t
 * - xi t, 2 t. Then r0' = 3 t0 - 2 r0, r1' = 3 t1 + 2 r1, r2' = 3 xi t5 +
 * 2 r2, r3' = 3 t4 - 2 r3, r4' = 3 t2 - 2 r4, r5' = 3 t3 + 2 r5. The result is
 * separate from the input. Each of three quartic squares uses the same five
 * temporary Fp2 slots, then emits two final coefficients.
 */
.set CS_SIZE, 488
LOCAL_FUNCTION crypto_bls_fp12_cyclotomic_square
    ENTER   CS_SIZE
    mov     %rsi, %rbx
    mov     %rdi, %rbp
    lea     288(%rdi), %r12
    /* r0, r1 quartic square and recombination. */
    C3      crypto_bls_fp2_mul, %rbp, 0, %r12, 96, %rsp, 0
    C3      crypto_bls_fp2_add, %rbp, 0, %r12, 96, %rsp, 96
    C2      crypto_bls_fp2_mul_nr, %r12, 96, %rsp, 192
    C3      crypto_bls_fp2_add, %rsp, 192, %rbp, 0, %rsp, 288
    C3      crypto_bls_fp2_mul, %rsp, 96, %rsp, 288, %rsp, 384
    C3      crypto_bls_fp2_sub, %rsp, 384, %rsp, 0, %rsp, 96
    C2      crypto_bls_fp2_mul_nr, %rsp, 0, %rsp, 192
    C3      crypto_bls_fp2_sub, %rsp, 96, %rsp, 192, %rsp, 288
    C3      crypto_bls_fp2_add, %rsp, 0, %rsp, 0, %rsp, 96
    C3      crypto_bls_fp2_sub, %rsp, 288, %rbp, 0, %rsp, 192
    C3      crypto_bls_fp2_add, %rsp, 192, %rsp, 192, %rsp, 384
    C3      crypto_bls_fp2_add, %rsp, 384, %rsp, 288, %rbx, 0
    C3      crypto_bls_fp2_add, %rsp, 96, %r12, 96, %rsp, 192
    C3      crypto_bls_fp2_add, %rsp, 192, %rsp, 192, %rsp, 384
    C3      crypto_bls_fp2_add, %rsp, 384, %rsp, 96, %rbx, 384
    /* r2, r3 quartic square and recombination. */
    C3      crypto_bls_fp2_mul, %r12, 0, %rbp, 192, %rsp, 0
    C3      crypto_bls_fp2_add, %r12, 0, %rbp, 192, %rsp, 96
    C2      crypto_bls_fp2_mul_nr, %rbp, 192, %rsp, 192
    C3      crypto_bls_fp2_add, %rsp, 192, %r12, 0, %rsp, 288
    C3      crypto_bls_fp2_mul, %rsp, 96, %rsp, 288, %rsp, 384
    C3      crypto_bls_fp2_sub, %rsp, 384, %rsp, 0, %rsp, 96
    C2      crypto_bls_fp2_mul_nr, %rsp, 0, %rsp, 192
    C3      crypto_bls_fp2_sub, %rsp, 96, %rsp, 192, %rsp, 288
    C3      crypto_bls_fp2_add, %rsp, 0, %rsp, 0, %rsp, 96
    C3      crypto_bls_fp2_sub, %rsp, 288, %rbp, 96, %rsp, 192
    C3      crypto_bls_fp2_add, %rsp, 192, %rsp, 192, %rsp, 384
    C3      crypto_bls_fp2_add, %rsp, 384, %rsp, 288, %rbx, 96
    C3      crypto_bls_fp2_add, %rsp, 96, %r12, 192, %rsp, 192
    C3      crypto_bls_fp2_add, %rsp, 192, %rsp, 192, %rsp, 384
    C3      crypto_bls_fp2_add, %rsp, 384, %rsp, 96, %rbx, 480
    /* r4, r5 quartic square and recombination. */
    C3      crypto_bls_fp2_mul, %rbp, 96, %r12, 192, %rsp, 0
    C3      crypto_bls_fp2_add, %rbp, 96, %r12, 192, %rsp, 96
    C2      crypto_bls_fp2_mul_nr, %r12, 192, %rsp, 192
    C3      crypto_bls_fp2_add, %rsp, 192, %rbp, 96, %rsp, 288
    C3      crypto_bls_fp2_mul, %rsp, 96, %rsp, 288, %rsp, 384
    C3      crypto_bls_fp2_sub, %rsp, 384, %rsp, 0, %rsp, 96
    C2      crypto_bls_fp2_mul_nr, %rsp, 0, %rsp, 192
    C3      crypto_bls_fp2_sub, %rsp, 96, %rsp, 192, %rsp, 288
    C3      crypto_bls_fp2_add, %rsp, 0, %rsp, 0, %rsp, 96
    C3      crypto_bls_fp2_sub, %rsp, 288, %rbp, 192, %rsp, 192
    C3      crypto_bls_fp2_add, %rsp, 192, %rsp, 192, %rsp, 384
    C3      crypto_bls_fp2_add, %rsp, 384, %rsp, 288, %rbx, 192
    C2      crypto_bls_fp2_mul_nr, %rsp, 96, %rsp, 288
    C3      crypto_bls_fp2_add, %rsp, 288, %r12, 0, %rsp, 192
    C3      crypto_bls_fp2_add, %rsp, 192, %rsp, 192, %rsp, 384
    C3      crypto_bls_fp2_add, %rsp, 384, %rsp, 288, %rbx, 288
    xor     %eax, %eax
    LEAVE   CS_SIZE
END_FUNCTION crypto_bls_fp12_cyclotomic_square
    .space 80  /* Preserve subsequent linked addresses. */

/*
 * crypto_bls_fp12_cyclotomic_pow(base, exponent, result): base^e
 * (Fp12.powNat) for base in the cyclotomic subgroup, with e the u64 at
 * exponent, a public value. Starts with base at the top set bit of e, then
 * squares with crypto_bls_fp12_cyclotomic_square, and multiplies by base where
 * a bit of e is 1. result must not be base.
 */
LOCAL_FUNCTION crypto_bls_fp12_cyclotomic_pow
    ENTER   584
    mov     %rdx, %rbx
    mov     %rdi, %rbp
    mov     (%rsi), %r12
    test    %r12, %r12
    jnz     1f
    SET_ONE %rbx, 0                         /* e = 0: 1 */
    ZERO    %rbx, 48, 528
    jmp     9f
1:  xor     %eax, %eax
85: mov     0(%rbp,%rax), %rcx
    mov     %rcx, (%rbx,%rax)
    add     $8, %rax
    cmp     $576, %rax
    jne     85b
    bsr     %r12, %r13                      /* the bit below the top set bit */
    sub     $1, %r13
    js      9f
2:  C2      crypto_bls_fp12_cyclotomic_square, %rbx, 0, %rsp, 0
    mov     %r12, %rax
    mov     %r13d, %ecx
    shr     %cl, %rax
    test    $1, %al
    jz      8f
    F12MUL  %rbx, 0, %rsp, 0, %rbp, 0
    jmp     3f
8:  xor     %eax, %eax
85: mov     0(%rsp,%rax), %rcx
    mov     %rcx, (%rbx,%rax)
    add     $8, %rax
    cmp     $576, %rax
    jne     85b
3:  sub     $1, %r13
    jns     2b
9:  xor     %eax, %eax
    LEAVE   584
END_FUNCTION crypto_bls_fp12_cyclotomic_pow
    .space 811  /* Preserve subsequent linked addresses. */

/* ---------------------------------------------------------------- Pairing (Pairing.lean) */

/*
 * A line value c0 + c2 w^2 + c3 w^3 (lineValue) is kept as its three Fp2
 * values: c0 at 0, c2 at 96, c3 at 192 (288 bytes). In Fp12 = Fp6[w] it is
 * (c0 + c2 v) + (c3 v) w.
 */

/*
 * crypto_bls_fp12_square(a, result): a^2: with a = a0 + a1 w and t = a0 a1,
 * c0 = (a0 + a1)(a0 + a1 v) - t - t v, c1 = 2 t. The input and output are disjoint.
 */
.set SQ_T, 0
.set SQ_A, 288
.set SQ_SIZE, 584
LOCAL_FUNCTION crypto_bls_fp12_square
    ENTER   SQ_SIZE
    mov     %rsi, %rbx
    mov     %rdi, %rbp
    F6MUL   %rsp, SQ_T, %rbp, 0, %rbp, 288
    F6ADD   %rsp, SQ_A, %rbp, 0, %rbp, 288
    C2      crypto_bls_fp6_mul_v, %rbp, 288, %rbx, 0
    F6ADD   %rbx, 288, %rbp, 0, %rbx, 0
    F6MUL   %rbx, 0, %rsp, SQ_A, %rbx, 288
    F6SUB   %rsp, SQ_A, %rbx, 0, %rsp, SQ_T
    C2      crypto_bls_fp6_mul_v, %rsp, SQ_T, %rbx, 288
    F6SUB   %rbx, 0, %rsp, SQ_A, %rbx, 288
    F6ADD   %rbx, 288, %rsp, SQ_T, %rsp, SQ_T
    xor     %eax, %eax
    LEAVE   SQ_SIZE
END_FUNCTION crypto_bls_fp12_square

/*
 * crypto_bls_fp12_mul_line(f, line, result) -> status.
 * Multiply a + b w by the sparse line (l + t v) + z v w.
 * The low half adds b z v^2 to a (l + t v) and the high half
 * adds a z v to b (l + t v). Both use the same five Fp2 slots.
 */
.set LM_SIZE, 488
LOCAL_FUNCTION crypto_bls_fp12_mul_line
    ENTER   LM_SIZE
    mov     %rdx, %rbx
    mov     %rdi, %rbp
    lea     288(%rdi), %r12
    mov     %rsi, %r13
    /* Low half. */
    C3      crypto_bls_fp2_mul, %rbp, 0, %r13, 0, %rsp, 0
    C3      crypto_bls_fp2_mul, %rbp, 96, %r13, 96, %rsp, 96
    C3      crypto_bls_fp2_add, %rbp, 0, %rbp, 96, %rsp, 192
    C3      crypto_bls_fp2_add, %r13, 0, %r13, 96, %rsp, 288
    C3      crypto_bls_fp2_mul, %rsp, 192, %rsp, 288, %rsp, 384
    C3      crypto_bls_fp2_sub, %rsp, 384, %rsp, 0, %rsp, 192
    C3      crypto_bls_fp2_sub, %rsp, 192, %rsp, 96, %rsp, 288
    C3      crypto_bls_fp2_mul, %r12, 192, %r13, 192, %rsp, 384
    C2      crypto_bls_fp2_mul_nr, %rsp, 384, %rsp, 192
    C3      crypto_bls_fp2_add, %rsp, 288, %rsp, 192, %rbx, 96
    C3      crypto_bls_fp2_mul, %rbp, 192, %r13, 96, %rsp, 192
    C2      crypto_bls_fp2_mul_nr, %rsp, 192, %rsp, 288
    C3      crypto_bls_fp2_add, %rsp, 288, %rsp, 0, %rsp, 384
    C3      crypto_bls_fp2_mul, %r12, 96, %r13, 192, %rsp, 192
    C2      crypto_bls_fp2_mul_nr, %rsp, 192, %rsp, 288
    C3      crypto_bls_fp2_add, %rsp, 384, %rsp, 288, %rbx, 0
    C3      crypto_bls_fp2_mul, %rbp, 192, %r13, 0, %rsp, 192
    C3      crypto_bls_fp2_add, %rsp, 192, %rsp, 96, %rsp, 288
    C3      crypto_bls_fp2_mul, %r12, 0, %r13, 192, %rsp, 384
    C3      crypto_bls_fp2_add, %rsp, 288, %rsp, 384, %rbx, 192
    /* High half. */
    C3      crypto_bls_fp2_mul, %r12, 0, %r13, 0, %rsp, 0
    C3      crypto_bls_fp2_mul, %r12, 96, %r13, 96, %rsp, 96
    C3      crypto_bls_fp2_add, %r12, 0, %r12, 96, %rsp, 192
    C3      crypto_bls_fp2_add, %r13, 0, %r13, 96, %rsp, 288
    C3      crypto_bls_fp2_mul, %rsp, 192, %rsp, 288, %rsp, 384
    C3      crypto_bls_fp2_sub, %rsp, 384, %rsp, 0, %rsp, 192
    C3      crypto_bls_fp2_sub, %rsp, 192, %rsp, 96, %rsp, 288
    C3      crypto_bls_fp2_mul, %rbp, 0, %r13, 192, %rsp, 384
    C3      crypto_bls_fp2_add, %rsp, 288, %rsp, 384, %rbx, 384
    C3      crypto_bls_fp2_mul, %r12, 192, %r13, 96, %rsp, 192
    C2      crypto_bls_fp2_mul_nr, %rsp, 192, %rsp, 288
    C3      crypto_bls_fp2_add, %rsp, 288, %rsp, 0, %rsp, 384
    C3      crypto_bls_fp2_mul, %rbp, 192, %r13, 192, %rsp, 192
    C2      crypto_bls_fp2_mul_nr, %rsp, 192, %rsp, 288
    C3      crypto_bls_fp2_add, %rsp, 384, %rsp, 288, %rbx, 288
    C3      crypto_bls_fp2_mul, %r12, 192, %r13, 0, %rsp, 192
    C3      crypto_bls_fp2_add, %rsp, 192, %rsp, 96, %rsp, 288
    C3      crypto_bls_fp2_mul, %rbp, 96, %r13, 192, %rsp, 384
    C3      crypto_bls_fp2_add, %rsp, 288, %rsp, 384, %rbx, 480
    xor     %eax, %eax
    LEAVE   LM_SIZE
END_FUNCTION crypto_bls_fp12_mul_line

/*
 * crypto_bls_miller_double(line, t, p, work): the line of millerDouble: with
 * T the G2 point at t and P = (xp, yp) at p, the tangent line at T, valued
 * at P, then T = 2 T with the steps of crypto_bls_g2_double, from the
 * squares the line already has (xx = X^2, Y^2, 3 xx, 2 Y Z). work holds 768
 * bytes of temporaries.
 */
.set MD_XX, 0
.set MD_ZZ, 96
.set MD_A, 192
.set MD_B, 288
.set MD_C, 384
.set MD_T, 480
.set MD_D, 576
.set MD_Z3, 672
LOCAL_FUNCTION crypto_bls_miller_double
    ENTER   8
    mov     %rdi, %rbx                         /* line */
    mov     %rsi, %rbp                         /* T */
    mov     %rdx, %r12                         /* P */
    mov     %rcx, %r13                         /* work */
    F2SQR   %r13, MD_XX, %rbp, 0              /* xx = X^2, zz = Z^2, b = Y^2 */
    F2SQR   %r13, MD_ZZ, %rbp, 192
    F2SQR   %r13, MD_B, %rbp, 96
    F2ADD   %r13, MD_A, %r13, MD_XX, %r13, MD_XX  /* a = 3 xx */
    F2ADD   %r13, MD_A, %r13, MD_A, %r13, MD_XX
    F2MUL   %rbx, 0, %r13, MD_A, %rbp, 0        /* c0 = 3 xx X - 2 Y^2 */
    F2ADD   %r13, MD_T, %r13, MD_B, %r13, MD_B
    F2SUB   %rbx, 0, %rbx, 0, %r13, MD_T
    lea     MD_T(%r13), %r14
    F2MUL   %r14, 0, %r13, MD_A, %r13, MD_ZZ    /* c2 = -(3 xx zz xp) */
    C3      crypto_bls_fp2_mul_fp, %r14, 0, %r12, 0, %rbx, 96
    C2      crypto_bls_fp2_neg_legacy, %rbx, 96, %rbx, 96
    F2ADD   %r13, MD_D, %rbp, 96, %rbp, 96     /* z3 = 2 Y Z, c3 = z3 zz yp = 2 Y zz Z yp */
    F2MUL   %r13, MD_Z3, %r13, MD_D, %rbp, 192
    F2MUL   %r14, 0, %r13, MD_Z3, %r13, MD_ZZ
    C3      crypto_bls_fp2_mul_fp, %r14, 0, %r12, 48, %rbx, 192
    /* Preserve the offsets of the following linked call sites. */
    nopl    (%rax)
    IS_ZERO %rbp, 192, 96                    /* T = 2 T as crypto_bls_g2_double does: infinity stays */
    jz      9f
    F2SQR   %r13, MD_C, %r13, MD_B            /* C = b^2 */
    F2ADD   %r13, MD_D, %rbp, 0, %r13, MD_B    /* D = 2 ((X + b)^2 - xx - C) */
    F2SQR   %r13, MD_T, %r13, MD_D
    F2SUB   %r13, MD_T, %r13, MD_T, %r13, MD_XX
    F2SUB   %r13, MD_T, %r13, MD_T, %r13, MD_C
    F2ADD   %r13, MD_D, %r13, MD_T, %r13, MD_T
    F2SQR   %r13, MD_XX, %r13, MD_A           /* F = a^2 */
    F2ADD   %r13, MD_T, %r13, MD_D, %r13, MD_D /* X' = F - 2 D */
    F2SUB   %rbp, 0, %r13, MD_XX, %r13, MD_T
    C3      crypto_bls_fp2_sub, %r13, MD_D, %rbp, 0, %r13, MD_T    /* Y' = a (D - X') - 8 C */
    F2MUL   %rbp, 96, %r13, MD_A, %r13, MD_T
    F2ADD   %r13, MD_T, %r13, MD_C, %r13, MD_C
    F2ADD   %r13, MD_T, %r13, MD_T, %r13, MD_T
    F2ADD   %r13, MD_T, %r13, MD_T, %r13, MD_T
    F2SUB   %rbp, 96, %rbp, 96, %r13, MD_T
    COPY    %rbp, 192, %r13, MD_Z3, 96         /* Z' = z3 */
9:
    LEAVE   8
END_FUNCTION crypto_bls_miller_double

/*
 * crypto_bls_miller_add(line, t, q, p, work): the line of millerAdd: with
 * Q = (xq, yq) at q, the line through T and Q, valued at P, then T = T + Q.
 * work holds 672 bytes: Q in Jacobian coordinates, then the temporaries.
 */
.set MA_ZZ, 288
.set MA_N, 384
.set MA_D, 480
.set MA_U, 576
LOCAL_FUNCTION crypto_bls_miller_add
    ENTER   8
    mov     %rdi, %rbx                         /* line */
    mov     %rsi, %rbp                         /* T */
    mov     %rdx, %r12                         /* Q */
    mov     %rcx, %r13                         /* P */
    mov     %r8, %r14                         /* work */
    F2SQR   %r14, MA_ZZ, %rbp, 192   /* zz = Z^2 */
    F2MUL   %r14, MA_U, %r12, 96, %r14, MA_ZZ    /* n = yq zz Z - Y */
    F2MUL   %r14, MA_N, %r14, MA_U, %rbp, 192
    F2SUB   %r14, MA_N, %r14, MA_N, %rbp, 96
    F2MUL   %r14, MA_U, %r12, 0, %r14, MA_ZZ     /* d = (xq zz - X) Z */
    F2SUB   %r14, MA_U, %r14, MA_U, %rbp, 0
    F2MUL   %r14, MA_D, %r14, MA_U, %rbp, 192
    F2MUL   %rbx, 0, %r14, MA_N, %r12, 0        /* c0 = n xq - d yq */
    F2MUL   %r14, MA_U, %r14, MA_D, %r12, 96
    F2SUB   %rbx, 0, %rbx, 0, %r14, MA_U
    C3      crypto_bls_fp2_mul_fp, %r14, MA_N, %r13, 0, %rbx, 96  /* c2 = -(n xp) */
    C2      crypto_bls_fp2_neg_legacy, %rbx, 96, %rbx, 96
    C3      crypto_bls_fp2_mul_fp, %r14, MA_D, %r13, 48, %rbx, 192  /* c3 = d yp */
    /* Form Q in work[0..288) and copy T to work[288..576). */
    mov     %r12, %rsi
    mov     %r14, %rdi
    mov     $24, %ecx
82: mov     (%rsi), %rax
    mov     %rax, (%rdi)
    add     $8, %rsi
    add     $8, %rdi
    dec     %ecx
    jnz     82b
    SET_ONE %r14, 192
    ZERO    %r14, 240, 48
    mov     %rbp, %rsi
    lea     288(%r14), %rdi
    mov     $36, %ecx
82: mov     (%rsi), %rax
    mov     %rax, (%rdi)
    add     $8, %rsi
    add     $8, %rdi
    dec     %ecx
    jnz     82b
    C3      crypto_bls_g2_add, %r14, 288, %r14, 0, %rbp, 0
    LEAVE   8
END_FUNCTION crypto_bls_miller_add
/* Keep subsequent linked entry addresses stable. */
.space 278

/*
 * crypto_bls_miller_loop(f, pairs, count, work): the product of
 * millerLoop(Q_i, P_i) for the count pairs, in one loop: each pair entry
 * (576 bytes) holds Q = (xq, yq) at 0, P = (xp, yp) at 192 and its T at 288.
 * T_i = Q_i and f = 1; then for each bit of |x| below its top bit, f = f^2
 * (not for the first bit, where f = 1), then for each pair the double step,
 * f = f l, and on a set bit for each pair the add step, f = f l. work holds
 * 1056 bytes: the line, then the work of the steps.
 */
.set ML_LINE, 0
.set ML_STEP, 288
LOCAL_FUNCTION crypto_bls_miller_loop
    ENTER   8
    mov     %rdi, %rbx                      /* f */
    mov     %rsi, %rbp                      /* the pairs */
    mov     %rdx, %r12                      /* count */
    mov     %rcx, %r13                      /* work */
    mov     %rbp, %r15                      /* T_i = (xq, yq, 1) */
    mov     %r12, (%rsp)
0:  COPY    %r15, 288, %r15, 0, 192
    SET_ONE %r15, 480
    ZERO    %r15, 528, 48
    add     $576, %r15
    subq    $1, (%rsp)
    jnz     0b
    SET_ONE %rbx, 0                         /* f = 1 */
    ZERO    %rbx, 48, 528
    mov     $62, %r14d                      /* bits 62 to 0; bit 63 is the top bit */
1:  cmp     $62, %r14
    je      2f
    /* Use the idle step workspace for the disjoint square result. */
    C2      crypto_bls_fp12_square, %rbx, 0, %r13, 0
    xor     %eax, %eax
81: mov     (%r13,%rax), %rcx
    mov     %rcx, (%rbx,%rax)
    add     $8, %rax
    cmp     $576, %rax
    jne     81b
2:  mov     %rbp, %r15
    mov     %r12, (%rsp)
3:  lea     ML_LINE(%r13), %rdi             /* the double step of each pair */
    lea     288(%r15), %rsi
    lea     192(%r15), %rdx
    lea     ML_STEP(%r13), %rcx
    call    crypto_bls_miller_double
    C3      crypto_bls_fp12_mul_line, %rbx, 0, %r13, ML_LINE, %r13, ML_STEP
    xor     %eax, %eax
82: mov     ML_STEP(%r13,%rax), %rcx
    mov     %rcx, (%rbx,%rax)
    add     $8, %rax
    cmp     $576, %rax
    jne     82b
    add     $576, %r15
    subq    $1, (%rsp)
    jnz     3b
    mov     927f(%rip), %rax                /* |x| */
    mov     %r14d, %ecx
    shr     %cl, %rax
    test    $1, %al
    jz      5f
    mov     %rbp, %r15
    mov     %r12, (%rsp)
4:  lea     ML_LINE(%r13), %rdi             /* the add step of each pair */
    lea     288(%r15), %rsi
    mov     %r15, %rdx
    lea     192(%r15), %rcx
    lea     ML_STEP(%r13), %r8
    call    crypto_bls_miller_add
    C3      crypto_bls_fp12_mul_line, %rbx, 0, %r13, ML_LINE, %r13, ML_STEP
    xor     %eax, %eax
82: mov     ML_STEP(%r13,%rax), %rcx
    mov     %rcx, (%rbx,%rax)
    add     $8, %rax
    cmp     $576, %rax
    jne     82b
    add     $576, %r15
    subq    $1, (%rsp)
    jnz     4b
5:  sub     $1, %r14
    jns     1b
    LEAVE   8
END_FUNCTION crypto_bls_miller_loop

/*
 * crypto_bls_final_exponentiation(f, work, result) -> status.
 * Five Fp12 slots follow the scratch size. Slot M holds the easy part.
 * The other four slots are reused after the last read of each intermediate.
 */
.set FE_T, 0
.set FE_M, 576
.set FE_A, 1152
.set FE_B, 1728
.set FE_C, 2304
LOCAL_FUNCTION crypto_bls_final_exponentiation
    ENTER   8
    mov     (%rsi), %rax
    cmp     $CRYPTO_BLS_FE_SIZE, %rax
    jae     1f
    mov     $CRYPTO_BUFFER_TOO_SMALL, %eax
    jmp     2f
1:  mov     %rdx, %rbx
    mov     %rdi, %rbp
    lea     8(%rsi), %r12
    lea     927f(%rip), %r13                /* |x|, |x| + 1, (|x| + 1) / 3 */
    C2      crypto_bls_fp12_inverse, %rbp, 0, %r12, FE_T        /* t = conj(f) / f */
    C2      crypto_bls_fp12_conjugate, %rbp, 0, %r12, FE_A
    F12MUL  %r12, FE_B, %r12, FE_A, %r12, FE_T
    C2      crypto_bls_fp12_frobenius, %r12, FE_B, %r12, FE_A   /* m = frob(frob(t)) t */
    C2      crypto_bls_fp12_frobenius, %r12, FE_A, %r12, FE_T
    F12MUL  %r12, FE_M, %r12, FE_T, %r12, FE_B
    C3      crypto_bls_fp12_cyclotomic_pow, %r12, FE_M, %r13, 16, %r12, FE_T   /* a = (m^((|x| + 1) / 3))^(|x| + 1) */
    C3      crypto_bls_fp12_cyclotomic_pow, %r12, FE_T, %r13, 8, %r12, FE_A
    C3      crypto_bls_fp12_cyclotomic_pow, %r12, FE_A, %r13, 0, %r12, FE_T    /* b = frob(a) conj(a^|x|) */
    C2      crypto_bls_fp12_conjugate, %r12, FE_T, %r12, FE_B
    C2      crypto_bls_fp12_frobenius, %r12, FE_A, %r12, FE_T
    F12MUL  %r12, FE_A, %r12, FE_T, %r12, FE_B
    C3      crypto_bls_fp12_cyclotomic_pow, %r12, FE_A, %r13, 0, %r12, FE_T    /* c = (b^|x|)^|x| frob(frob(b)) conj(b) */
    C3      crypto_bls_fp12_cyclotomic_pow, %r12, FE_T, %r13, 0, %r12, FE_B
    C2      crypto_bls_fp12_frobenius, %r12, FE_A, %r12, FE_T
    C2      crypto_bls_fp12_frobenius, %r12, FE_T, %r12, FE_C
    F12MUL  %r12, FE_T, %r12, FE_B, %r12, FE_C
    C2      crypto_bls_fp12_conjugate, %r12, FE_A, %r12, FE_B
    F12MUL  %r12, FE_A, %r12, FE_T, %r12, FE_B
    F12MUL  %rbx, 0, %r12, FE_A, %r12, FE_M /* c m */
2:  LEAVE   8
END_FUNCTION crypto_bls_final_exponentiation
    .space 32  /* Preserve subsequent linked addresses. */

/*
 * crypto_bls_pairing_check(pairs, work, valid): pairingCheck: the u64 1 when
 * the product of e(P_i, Q_i) is 1, else 0. pairs holds a u64 count, then the
 * pairs, each a G1 point and a G2 point (432 bytes). A pair with a point at
 * infinity counts as 1. The other pairs go in groups of up to PC_GROUP to
 * crypto_bls_miller_loop, in affine coordinates; it multiplies the conj of
 * each group's product. work holds 4608 bytes.
 */
.set PC_GROUP, 4
.set PC_ACC, 0
.set PC_F, 576
.set PC_E, 1152
.set PC_ML, PC_E + 576 * PC_GROUP
.set PC_R, 576
.set PC_FE, 1152
.if PC_FE + CRYPTO_BLS_FE_SIZE > 4608
.error "final exponentiation scratch"
.endif
.if PC_ML + 1056 > 4608
.error "pairing_check work"
.endif
/* The group of r15 pairs: acc = acc conj(their product); r15 = 0. */
.macro PC_FLUSH
    lea     PC_F(%rbp), %rdi
    lea     PC_E(%rbp), %rsi
    mov     %r15, %rdx
    lea     PC_ML(%rbp), %rcx
    call    crypto_bls_miller_loop
    /* The Miller loop has finished reading the affine entries in PC_E. */
    C2      crypto_bls_fp12_conjugate, %rbp, PC_F, %rbp, PC_E
    F12MUL  %rbp, PC_F, %rbp, PC_ACC, %rbp, PC_E
    xor     %eax, %eax
85: mov     PC_F(%rbp,%rax), %rcx
    mov     %rcx, (%rbp,%rax)
    lea     8(%rax), %rax
    cmp     $(576), %rax
    jne     85b
    xor     %r15d, %r15d
.endm
LOCAL_FUNCTION crypto_bls_pairing_check
    ENTER   8
    mov     %rdi, %rbx
    mov     %rsi, %rbp                      /* work */
    mov     %rdx, %r12                      /* valid */
    mov     (%rbx), %r13                    /* count */
    lea     8(%rbx), %r14                   /* the first pair */
    xor     %r15d, %r15d                    /* pairs in the group */
    SET_ONE %rbp, PC_ACC
    ZERO    %rbp, PC_ACC + 48, 528
    test    %r13, %r13
    jz      5f
1:  IS_ZERO %r14, 96, 48                    /* skip a point at infinity */
    jz      2f
    IS_ZERO %r14, 144 + 192, 96
    jz      2f
    imul    $576, %r15, %rbx                /* the entry: Q, then P */
    lea     PC_E(%rbp,%rbx), %rbx
    C2      crypto_bls_g2_affine, %r14, 144, %rbx, 0
    C2      crypto_bls_g1_affine, %r14, 0, %rbx, 192
    add     $1, %r15
2:  add     $432, %r14
    sub     $1, %r13
    jz      3f
    cmp     $PC_GROUP, %r15
    jne     1b
3:  test    %r15, %r15
    jz      5f
    PC_FLUSH
    test    %r13, %r13
    jnz     1b
5:  movq    $CRYPTO_BLS_FE_SIZE, PC_FE(%rbp)
    C3      crypto_bls_final_exponentiation, %rbp, PC_ACC, %rbp, PC_FE, %rbp, PC_R
    lea     900f+BLS_FP_RECORD_ONE(%rip), %r9       /* is it 1? */
    EQUAL   %rbp, PC_R, %r9, 0, 48
    jnz     6f
    IS_ZERO %rbp, PC_R + 48, 528
6:  setz    %al
    movzbl  %al, %eax
    mov     %rax, (%r12)
    LEAVE   8
END_FUNCTION crypto_bls_pairing_check
    .space 21  /* Preserve subsequent linked addresses. */

/* ---------------------------------------------------------------- Verification (Signatures.lean) */

/*
 * crypto_bls_core_verify(public_key, message, signature, work, valid):
 * coreVerify with the DST: the u64 1 when the signature decompresses into
 * G2, the key passes KeyValidate, and e(P, R) e(-PK, H(message)) = 1, else
 * 0. work: the 2 pairs (880 bytes), then the hash work or the pairing work.
 */
.set CV_PAIRS, 0
.set CV_G1A, 8
.set CV_G2A, 152
.set CV_G1B, 440
.set CV_G2B, 584
.set CV_AREA, 880
.set CV_V, 0
.set CV_SIZE, 24
LOCAL_FUNCTION crypto_bls_core_verify
    ENTER   CV_SIZE
    mov     %rdi, %rbx                      /* public_key */
    mov     %rsi, %rbp                      /* message */
    mov     %rdx, %r12                      /* signature */
    mov     %rcx, %r13                      /* work */
    mov     %r8, %r14                       /* valid */
    movq    $0, (%r14)
    mov     %r12, %rdi                      /* R: decompress, subgroup check */
    lea     CV_G2A(%r13), %rsi
    call    crypto_bls_g2_uncompress
    test    %rax, %rax
    jnz     9f
    C2      crypto_bls_g2_in_subgroup, %r13, CV_G2A, %rsp, CV_V
    cmpq    $0, CV_V(%rsp)
    je      9f
    mov     %rbx, %rdi                      /* PK: KeyValidate */
    lea     CV_G1B(%r13), %rsi
    call    crypto_bls_key_validate_point
    test    %rax, %rax
    jnz     9f
    G2      crypto_bls_g1_neg, %r13, CV_G1B, %r13, CV_G1B
    mov     %rbp, %rdi                      /* Q = H(message) */
    lea     931f(%rip), %rsi
    lea     CV_AREA(%r13), %rdx
    lea     CV_G2B(%r13), %rcx
    call    crypto_bls_hash_to_g2_point
    test    %rax, %rax
    jnz     9f
    lea     904f(%rip), %r15                /* P: the generator of G1 */
    COPY    %r13, CV_G1A, %r15, 0, 96
    SET_ONE %r13, CV_G1A + 96
    movq    $2, CV_PAIRS(%r13)
    mov     %r13, %rdi
    lea     CV_AREA(%r13), %rsi
    mov     %r14, %rdx
    call    crypto_bls_pairing_check
9:  LEAVE   CV_SIZE
END_FUNCTION crypto_bls_core_verify

/* Jump to label when the scratch at rs is smaller than CRYPTO_BLS_SCRATCH + count of the message at rm. Uses rax. */
.macro SCRATCH_CHECK rs, rm, label
    mov     CRYPTO_BYTES_COUNT(\rm), %rax
    add     $CRYPTO_BLS_SCRATCH, %rax
    cmp     %rax, (\rs)
    jb      \label
.endm

/* crypto_bls_verify(public_key, message, signature, scratch, valid) -> status: verify. */
FUNCTION crypto_bls_verify
    ENTER   8
    SCRATCH_CHECK %rcx, %rsi, 8f
    add     $8, %rcx
    call    crypto_bls_core_verify
    mov     $CRYPTO_OK, %eax
    LEAVE   8
8:  mov     $CRYPTO_BUFFER_TOO_SMALL, %eax
    LEAVE   8
END_FUNCTION crypto_bls_verify

/*
 * crypto_bls_fast_verify(public_keys, message, signature, work, valid):
 * fastAggregateVerify: 0 for an empty list or a key that fails KeyValidate,
 * else crypto_bls_core_verify of the compressed sum of the keys. The sum
 * and its compressed form sit in work at 5488, after the area of
 * crypto_bls_core_verify.
 */
.set FV_AREA, 5488
.set FV_P, 0
.set FV_K, 144
LOCAL_FUNCTION crypto_bls_fast_verify
    ENTER   8
    mov     %rdi, %rbx
    mov     %rsi, %rbp
    mov     %rdx, %r12
    mov     %rcx, %r13
    mov     %r8, %r14
    movq    $0, (%r14)
    lea     FV_AREA(%r13), %r15             /* the sum, in work after the area of core_verify */
    mov     %rbx, %rdi
    lea     FV_P(%r15), %rsi
    call    crypto_bls_aggregate_keys
    test    %rax, %rax
    jnz     9f
    G2      crypto_bls_g1_compress, %r15, FV_P, %r15, FV_K
    lea     FV_K(%r15), %rdi
    mov     %rbp, %rsi
    mov     %r12, %rdx
    mov     %r13, %rcx
    mov     %r14, %r8
    call    crypto_bls_core_verify
9:  LEAVE   8
END_FUNCTION crypto_bls_fast_verify

/* crypto_bls_fast_aggregate_verify(public_keys, message, signature, scratch, valid) -> status: fastAggregateVerify. */
FUNCTION crypto_bls_fast_aggregate_verify
    ENTER   8
    SCRATCH_CHECK %rcx, %rsi, 8f
    add     $8, %rcx
    call    crypto_bls_fast_verify
    mov     $CRYPTO_OK, %eax
    LEAVE   8
8:  mov     $CRYPTO_BUFFER_TOO_SMALL, %eax
    LEAVE   8
END_FUNCTION crypto_bls_fast_aggregate_verify

/*
 * crypto_bls_eth_fast_aggregate_verify(public_keys, message, signature,
 * scratch, valid) -> status: ethFastAggregateVerify.
 */
FUNCTION crypto_bls_eth_fast_aggregate_verify
    ENTER   8
    SCRATCH_CHECK %rcx, %rsi, 8f
    cmpq    $0, CRYPTO_BLS_LIST_COUNT(%rdi)
    je      1f
    add     $8, %rcx
    call    crypto_bls_fast_verify
    mov     $CRYPTO_OK, %eax
    LEAVE   8
1:  cmpb    $0xC0, (%rdx)                   /* no key: 1 exactly for 0xC0 then 95 zero bytes */
    jne     2f
    TAIL_ZERO %rdx, 96
2:  sete    %al
    movzbl  %al, %eax
    mov     %rax, (%r8)
    mov     $CRYPTO_OK, %eax
    LEAVE   8
8:  mov     $CRYPTO_BUFFER_TOO_SMALL, %eax
    LEAVE   8
END_FUNCTION crypto_bls_eth_fast_aggregate_verify

/*
 * crypto_bls_core_verify_point(point, message, signature, work, valid):
 * crypto_bls_core_verify with the key as a point of G1 that is not the point
 * at infinity: the u64 1 when the signature decompresses into G2 and
 * e(P, R) e(-point, H(message)) = 1, else 0. work as for crypto_bls_core_verify.
 */
LOCAL_FUNCTION crypto_bls_core_verify_point
    ENTER   CV_SIZE
    mov     %rdi, %rbx                      /* point */
    mov     %rsi, %rbp                      /* message */
    mov     %rdx, %r12                      /* signature */
    mov     %rcx, %r13                      /* work */
    mov     %r8, %r14                       /* valid */
    movq    $0, (%r14)
    mov     %r12, %rdi                      /* R: decompress, subgroup check */
    lea     CV_G2A(%r13), %rsi
    call    crypto_bls_g2_uncompress
    test    %rax, %rax
    jnz     9f
    C2      crypto_bls_g2_in_subgroup, %r13, CV_G2A, %rsp, CV_V
    cmpq    $0, CV_V(%rsp)
    je      9f
    COPY    %r13, CV_G1B, %rbx, 0, 144      /* -point */
    G2      crypto_bls_g1_neg, %r13, CV_G1B, %r13, CV_G1B
    mov     %rbp, %rdi                      /* Q = H(message) */
    lea     931f(%rip), %rsi
    lea     CV_AREA(%r13), %rdx
    lea     CV_G2B(%r13), %rcx
    call    crypto_bls_hash_to_g2_point
    test    %rax, %rax
    jnz     9f
    lea     904f(%rip), %r15                /* P: the generator of G1 */
    COPY    %r13, CV_G1A, %r15, 0, 96
    SET_ONE %r13, CV_G1A + 96
    movq    $2, CV_PAIRS(%r13)
    mov     %r13, %rdi
    lea     CV_AREA(%r13), %rsi
    mov     %r14, %rdx
    call    crypto_bls_pairing_check
9:  LEAVE   CV_SIZE
END_FUNCTION crypto_bls_core_verify_point

/*
 * crypto_bls_fast_aggregate_verify_cached(keys, indices, cache, message,
 * signature, scratch, valid) -> status: fastAggregateVerify of the keys at
 * the indices, each key checked once through its cache entry. valid is the
 * 7th argument, on the stack.
 * rbx keys, rbp the next index, r12 cache, r13 work, r14 key i, r15 entry i.
 * Stack: the sum (G1Point) at 0, a point (G1Point) at 144, then message,
 * signature, valid and the indices left.
 */
.set FC_ACC, 0
.set FC_P, 144
.set FC_MSG, 288
.set FC_SIG, 296
.set FC_VALID, 304
.set FC_LEFT, 312
.set FC_SIZE, 328
FUNCTION crypto_bls_fast_aggregate_verify_cached
    ENTER   FC_SIZE
    SCRATCH_CHECK %r9, %rcx, 8f
    mov     %rdi, %rbx
    mov     %rdx, %r12
    lea     8(%r9), %r13
    mov     %rcx, FC_MSG(%rsp)
    mov     %r8, FC_SIG(%rsp)
    mov     (FC_SIZE + 56)(%rsp), %rax      /* valid: past the 6 saved registers and the return address */
    mov     %rax, FC_VALID(%rsp)
    movq    $0, (%rax)
    mov     CRYPTO_BLS_LIST_COUNT(%rsi), %rax
    test    %rax, %rax
    jz      9f                              /* no index: 0 */
    mov     %rax, FC_LEFT(%rsp)
    mov     CRYPTO_BLS_LIST_OFFSET(%rsi), %rbp
    add     %rsi, %rbp
    SET_ONE %rsp, FC_ACC                    /* the sum: the point at infinity */
    SET_ONE %rsp, FC_ACC + 48
    ZERO    %rsp, FC_ACC + 96, 48
1:  mov     (%rbp), %rax                    /* index i */
    add     $8, %rbp
    cmp     CRYPTO_BLS_CACHE_COUNT(%r12), %rax
    jae     9f                              /* at or past count: 0 */
    cmpq    $1, FC_LEFT(%rsp)               /* a hint: fetch the key and entry of the next index */
    jbe     11f
    mov     (%rbp), %rcx
    cmp     CRYPTO_BLS_CACHE_COUNT(%r12), %rcx
    jae     11f
    mov     %rcx, %rdx
    imul    CRYPTO_BLS_CACHE_KEY_STRIDE(%r12), %rdx
    add     %rbx, %rdx
    prefetcht0 (%rdx)
    prefetcht0 40(%rdx)
    imul    $CRYPTO_BLS_ENTRY_BYTES, %rcx, %rdx
    add     CRYPTO_BLS_CACHE_OFFSET(%r12), %rdx
    add     %r12, %rdx
    prefetcht0 (%rdx)
    prefetcht0 64(%rdx)
    prefetcht0 128(%rdx)
    prefetcht0 144(%rdx)
11: mov     %rax, %r14
    imul    CRYPTO_BLS_CACHE_KEY_STRIDE(%r12), %r14
    add     %rbx, %r14
    imul    $CRYPTO_BLS_ENTRY_BYTES, %rax, %r15
    add     CRYPTO_BLS_CACHE_OFFSET(%r12), %r15
    add     %r12, %r15
    cmpq    $0, CRYPTO_BLS_ENTRY_STATUS(%r15)
    je      3f                              /* empty: check the key */
    EQUAL   %r15, CRYPTO_BLS_ENTRY_KEY, %r14, 0, 48
    jnz     3f                              /* the entry of another key: check this one */
    cmpq    $2, CRYPTO_BLS_ENTRY_STATUS(%r15)
    je      9f                              /* a key that fails KeyValidate: 0 */
    jmp     4f
3:  mov     %r14, %rdi                      /* KeyValidate, then the entry */
    lea     FC_P(%rsp), %rsi
    call    crypto_bls_key_validate_point
    mov     %rax, %r8
    COPY    %r15, CRYPTO_BLS_ENTRY_KEY, %r14, 0, 48
    test    %r8, %r8
    jnz     32f
    COPY    %r15, CRYPTO_BLS_ENTRY_POINT, %rsp, FC_P, 96
    movq    $1, CRYPTO_BLS_ENTRY_STATUS(%r15)
    jmp     4f
32: movq    $2, CRYPTO_BLS_ENTRY_STATUS(%r15)
    jmp     9f
4:  C3      crypto_bls_g1_add_affine, %rsp, FC_ACC, %r15, CRYPTO_BLS_ENTRY_POINT, %rsp, FC_P  /* the affine point */
    lea     FC_P(%rsp), %rsi
    mov     %rsp, %rdi
    mov     $18, %ecx
    rep movsq
    subq    $1, FC_LEFT(%rsp)
    jnz     1b
    IS_ZERO %rsp, FC_ACC + 96, 48           /* the sum at infinity: 0 */
    jz      9f
    lea     FC_ACC(%rsp), %rdi
    mov     FC_MSG(%rsp), %rsi
    mov     FC_SIG(%rsp), %rdx
    mov     %r13, %rcx
    mov     FC_VALID(%rsp), %r8
    call    crypto_bls_core_verify_point
9:  mov     $CRYPTO_OK, %eax
90: LEAVE   FC_SIZE
8:  mov     $CRYPTO_BUFFER_TOO_SMALL, %eax
    jmp       90b
END_FUNCTION crypto_bls_fast_aggregate_verify_cached
    .fill 178, 1, 0x90  /* retain the following code offsets */

/*
 * crypto_bls_key_cache_fill(keys, &first, &count, cache) -> status: the entries of
 * the indices first to first + count - 1 below count of cache, each written as
 * crypto_bls_fast_aggregate_verify_cached writes it. rbx keys, rbp the index,
 * r12 cache, r13 the end, r14 key i, r15 entry i. Stack: a point (G1Point) at 0.
 */
.set KF_P, 0
.set KF_SIZE, 152
FUNCTION crypto_bls_key_cache_fill
80: ENTER   KF_SIZE
    mov     %rdi, %rbx
    mov     (%rsi), %rbp
    mov     %rcx, %r12
    mov     CRYPTO_BLS_CACHE_COUNT(%r12), %rax
    mov     %rbp, %r13                      /* the end: first + count, at most count of cache */
    add     (%rdx), %r13
    jc      1f
    cmp     %rax, %r13
    jbe     2f
1:  mov     %rax, %r13
2:  cmp     %r13, %rbp
    jae     9f
    mov     CRYPTO_BLS_CACHE_KEY_STRIDE(%r12), %r14
    imul    %rbp, %r14
    add     %rbx, %r14
    mov     $CRYPTO_BLS_ENTRY_BYTES, %r15d
    imul    %rbp, %r15
    add     CRYPTO_BLS_CACHE_OFFSET(%r12), %r15
    add     %r12, %r15
    cmpq    $0, CRYPTO_BLS_ENTRY_STATUS(%r15)
    je      3f                              /* empty: check the key */
    xor     %eax, %eax
    .irp i, 0, 8, 16, 24, 32, 40
    mov     CRYPTO_BLS_ENTRY_KEY+\i(%r15), %r8
    xor     \i(%r14), %r8
    or      %r8, %rax
    .endr
    jz      4f                              /* the entry of this key stays */
3:  mov     %r14, %rdi                      /* KeyValidate, then the entry */
    lea     KF_P(%rsp), %rsi
    call    crypto_bls_key_validate_point
    mov     %rax, %r8
    COPY    %r15, CRYPTO_BLS_ENTRY_KEY, %r14, 0, 48
    test    %r8, %r8
    jnz     32f
    COPY    %r15, CRYPTO_BLS_ENTRY_POINT, %rsp, KF_P, 96
    movq    $1, CRYPTO_BLS_ENTRY_STATUS(%r15)
    jmp     4f
32: movq    $2, CRYPTO_BLS_ENTRY_STATUS(%r15)
4:  inc     %rbp
    jmp     2b
9:  xor     %eax, %eax
    LEAVE   KF_SIZE
END_FUNCTION crypto_bls_key_cache_fill
    /* Preserve the alignment and linked addresses of the KZG routines. */
    .space  0x220 - (. - 80b), 0x90

/* ---------------------------------------------------------------- Fr (Bls/Fr.lean), for KZG */

.macro RMUL ra, oa, rb, ob, rc, oc
    C3      crypto_kzg_fr_mul, \rb, \ob, \rc, \oc, \ra, \oa
.endm
/* Copy disjoint field and point buffers in 16-byte chunks. Uses xmm0. */
.macro KZG_COPY_16 rd, od, rs, os, n
    .set kzg_copy_offset, 0
    .rept (\n) / 16
    movdqu  (\os + kzg_copy_offset)(\rs), %xmm0
    movdqu  %xmm0, (\od + kzg_copy_offset)(\rd)
    .set kzg_copy_offset, kzg_copy_offset + 16
    .endr
.endm


/* The Fr element 1 (Montgomery form) at od(rd). Uses rax, rcx, rdx. */
.macro SET_FR_ONE rd, od, pool=940f
    lea     \pool+KZG_FR_RECORD_ONE(%rip), %rcx
    lea     \od(\rd), %rdx
    .irp i, 0, 8, 16, 24
    mov     \i(%rcx), %rax
    mov     %rax, \i(%rdx)
    .endr
.endm

/* The point at infinity of G1, (1, 1, 0), at od(rd). Uses rax, rcx, rdx. */
.macro G1_ZERO rd, od
    SET_ONE \rd, \od
    SET_ONE \rd, \od + 48
    ZERO    \rd, \od + 96, 48
.endm

/*
 * crypto_kzg_fr_mul(a, b, result): a * b / 2^256 mod r, for a < 2^256 and
 * b < r (CIOS). Disjoint result; returns CRYPTO_OK. rdi a, rbx b, T r8 to r13, b_i and q
 * rcx, rbp the carry limb; result is kept in rsi.
 */
LOCAL_FUNCTION crypto_kzg_fr_mul
    push    %rbx
    UNWIND_PUSH %rbx
    push    %rbp
    UNWIND_PUSH %rbp
    push    %r12
    UNWIND_PUSH %r12
    push    %r13
    UNWIND_PUSH %r13
    push    %rdi
    UNWIND_PUSH %rdi
    UNWIND_END_PROLOGUE
    mov     %rsi, %rbx
    mov     %rdx, %rsi
    xor     %r8d, %r8d
    xor     %r9d, %r9d
    xor     %r10d, %r10d
    xor     %r11d, %r11d
    xor     %r12d, %r12d
    .irp off, 0, 8, 16, 24
    xor     %r13d, %r13d
    mov     \off(%rbx), %rcx                /* T += a * b_i */
    mov     (%rdi), %rax
    mul     %rcx
    add     %rax, %r8
    adc     $0, %rdx
    mov     %rdx, %rbp
    mov     8(%rdi), %rax
    mul     %rcx
    add     %rbp, %rax
    adc     $0, %rdx
    add     %rax, %r9
    adc     $0, %rdx
    mov     %rdx, %rbp
    mov     16(%rdi), %rax
    mul     %rcx
    add     %rbp, %rax
    adc     $0, %rdx
    add     %rax, %r10
    adc     $0, %rdx
    mov     %rdx, %rbp
    mov     24(%rdi), %rax
    mul     %rcx
    add     %rbp, %rax
    adc     $0, %rdx
    add     %rax, %r11
    adc     $0, %rdx
    add     %rdx, %r12
    adc     $0, %r13
    mov     %r8, %rcx                       /* q = T0 * -r^-1 mod 2^64 */
    imul    940f+KZG_FR_RECORD_INVERSE(%rip), %rcx
    mov     940f(%rip), %rax                /* T = (T + q * r) / 2^64 */
    mul     %rcx
    add     %rax, %r8
    adc     $0, %rdx
    mov     %rdx, %rbp
    mov     940f+8(%rip), %rax
    mul     %rcx
    add     %rbp, %rax
    adc     $0, %rdx
    add     %r9, %rax
    adc     $0, %rdx
    mov     %rax, %r8
    mov     %rdx, %rbp
    mov     940f+16(%rip), %rax
    mul     %rcx
    add     %rbp, %rax
    adc     $0, %rdx
    add     %r10, %rax
    adc     $0, %rdx
    mov     %rax, %r9
    mov     %rdx, %rbp
    mov     940f+24(%rip), %rax
    mul     %rcx
    add     %rbp, %rax
    adc     $0, %rdx
    add     %r11, %rax
    adc     $0, %rdx
    mov     %rax, %r10
    mov     %r12, %r11
    add     %rdx, %r11
    adc     $0, %r13
    mov     %r13, %r12
    .endr
    mov     %r8, %rax                       /* T - r when T >= r */
    sub     940f(%rip), %rax
    mov     %r9, %rcx
    sbb     940f+8(%rip), %rcx
    mov     %r10, %rdx
    sbb     940f+16(%rip), %rdx
    mov     %r11, %rdi
    sbb     940f+24(%rip), %rdi
    sbb     $0, %r12
    cmovae  %rax, %r8
    cmovae  %rcx, %r9
    cmovae  %rdx, %r10
    cmovae  %rdi, %r11
    mov     %r8, (%rsi)
    mov     %r9, 8(%rsi)
    mov     %r10, 16(%rsi)
    mov     %r11, 24(%rsi)
    xor     %eax, %eax
    UNWIND_BEGIN_EPILOGUE
    pop     %rdi
    UNWIND_POP %rdi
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
END_FUNCTION crypto_kzg_fr_mul

/* crypto_kzg_fr_add(a, b, result): a + b mod r for a, b < r. Disjoint result; returns CRYPTO_OK. */
LOCAL_FUNCTION crypto_kzg_fr_add
    UNWIND_END_PROLOGUE
    mov     (%rdi), %rax
    mov     8(%rdi), %rcx
    mov     16(%rdi), %r8
    mov     24(%rdi), %r9
    add     (%rsi), %rax
    adc     8(%rsi), %rcx
    adc     16(%rsi), %r8
    adc     24(%rsi), %r9                   /* canonical Fr operands sum to less than 2^256 */
    mov     %rax, %rdi
    mov     %rcx, %rsi
    mov     %r8, %r10
    mov     %r9, %r11
    sub     940f(%rip), %rax
    sbb     940f+8(%rip), %rcx
    sbb     940f+16(%rip), %r8
    sbb     940f+24(%rip), %r9
    cmovb   %rdi, %rax
    cmovb   %rsi, %rcx
    cmovb   %r10, %r8
    cmovb   %r11, %r9
    mov     %rax, (%rdx)
    mov     %rcx, 8(%rdx)
    mov     %r8, 16(%rdx)
    mov     %r9, 24(%rdx)
    xor     %eax, %eax
    ret
END_FUNCTION crypto_kzg_fr_add

/* crypto_kzg_fr_sub(a, b, result): a - b mod r for a, b < r. Disjoint result; returns CRYPTO_OK. */
LOCAL_FUNCTION crypto_kzg_fr_sub
    UNWIND_END_PROLOGUE
    mov     (%rdi), %rax
    mov     8(%rdi), %rcx
    mov     16(%rdi), %r8
    mov     24(%rdi), %r9
    sub     (%rsi), %rax
    sbb     8(%rsi), %rcx
    sbb     16(%rsi), %r8
    sbb     24(%rsi), %r9
    sbb     %rsi, %rsi                      /* all ones on a borrow */
    mov     940f(%rip), %rdi
    mov     940f+8(%rip), %r10
    mov     940f+16(%rip), %r11
    and     %rsi, %rdi
    and     %rsi, %r10
    and     %rsi, %r11
    and     940f+24(%rip), %rsi
    add     %rdi, %rax
    adc     %r10, %rcx
    adc     %r11, %r8
    adc     %rsi, %r9
    mov     %rax, (%rdx)
    mov     %rcx, 8(%rdx)
    mov     %r8, 16(%rdx)
    mov     %r9, 24(%rdx)
    xor     %eax, %eax
    ret
END_FUNCTION crypto_kzg_fr_sub

/* crypto_kzg_fr_neg(a, result): -a mod r, for a < r; 0 stays 0. Disjoint buffers. Returns status 0. */
LOCAL_FUNCTION crypto_kzg_fr_neg
    UNWIND_END_PROLOGUE
    mov     (%rdi), %rax
    or      8(%rdi), %rax
    or      16(%rdi), %rax
    or      24(%rdi), %rax
    neg     %rax
    sbb     %rdx, %rdx                     /* all ones when a != 0 */
    mov     940f(%rip), %rax
    mov     940f+8(%rip), %rcx
    mov     940f+16(%rip), %r8
    mov     940f+24(%rip), %r9
    sub     (%rdi), %rax
    sbb     8(%rdi), %rcx
    sbb     16(%rdi), %r8
    sbb     24(%rdi), %r9
    and     %rdx, %rax
    and     %rdx, %rcx
    and     %rdx, %r8
    and     %rdx, %r9
    mov     %rax, (%rsi)
    mov     %rcx, 8(%rsi)
    mov     %r8, 16(%rsi)
    mov     %r9, 24(%rsi)
    xor     %eax, %eax
    ret
END_FUNCTION crypto_kzg_fr_neg

/*
 * crypto_kzg_fr_pow(base, exponent, result) -> status: base^e, with e the
 * 4 little-endian limbs at exponent, a public value. Returns zero.
 */
.set RW_ACC, 0
.set RW_BASE, 32
.set RW_TMP, 64
.set RW_SIZE, 104
LOCAL_FUNCTION crypto_kzg_fr_pow
    ENTER   RW_SIZE
    mov     %rdx, %rbx
    mov     %rsi, %rbp
    COPY    %rsp, RW_BASE, %rdi, 0, 32
    SET_FR_ONE %rsp, RW_ACC
    mov     $255, %r12d                     /* bit index */
1:  mov     %r12, %rcx                      /* skip the zero bits above the top set bit */
    shr     $6, %rcx
    mov     (%rbp,%rcx,8), %rax
    mov     %r12, %rcx
    shr     %cl, %rax
    test    $1, %al
    jnz     2f
    sub     $1, %r12
    jns     1b
    jmp     4f
2:  RMUL    %rsp, RW_TMP, %rsp, RW_ACC, %rsp, RW_ACC
    mov     %r12, %rcx
    shr     $6, %rcx
    mov     (%rbp,%rcx,8), %rax
    mov     %r12, %rcx
    shr     %cl, %rax
    test    $1, %al
    jz      5f
    RMUL    %rsp, RW_ACC, %rsp, RW_TMP, %rsp, RW_BASE
    jmp     3f
5:  KZG_COPY_16 %rsp, RW_ACC, %rsp, RW_TMP, 32
3:  sub     $1, %r12
    jns     2b
4:  COPY    %rbx, 0, %rsp, RW_ACC, 32
    xor     %eax, %eax
    LEAVE   RW_SIZE
END_FUNCTION crypto_kzg_fr_pow

/* Input-first inverse of a canonical Montgomery Fr value, including zero. */
LOCAL_FUNCTION crypto_kzg_fr_inverse, 0
    UNWIND_END_PROLOGUE
    mov     %rsi, %rdx
    lea     941f(%rip), %rsi
    jmp     crypto_kzg_fr_pow
END_FUNCTION crypto_kzg_fr_inverse

/* Keep the linked Fr encoders at their checked displacement. */
    .org    crypto_kzg_fr_pow + 0x178
975:
    .quad   7
    .org    crypto_kzg_fr_pow + 0x180

/*
 * crypto_kzg_fr_from_bytes(bytes, result) -> status: the 32 big-endian bytes
 * as an element of Fr (Fr.fromBytesBE, bytesToBlsField).
 * CRYPTO_INVALID_ENCODING when the number is r or more; nothing is written.
 */
.set RB_N, 0
.set RB_SIZE, 40
LOCAL_FUNCTION crypto_kzg_fr_from_bytes
    ENTER   RB_SIZE
    mov     %rsi, %rbx
    .irp i, 0, 1, 2, 3
    mov     24-8*\i(%rdi), %rax
    bswap   %rax
    mov     %rax, RB_N+8*\i(%rsp)
    .endr
    mov     RB_N(%rsp), %rax                /* below r? */
    sub     940f(%rip), %rax
    mov     RB_N+8(%rsp), %rax
    sbb     940f+8(%rip), %rax
    mov     RB_N+16(%rsp), %rax
    sbb     940f+16(%rip), %rax
    mov     RB_N+24(%rsp), %rax
    sbb     940f+24(%rip), %rax
    jnc     9f
    lea     RB_N(%rsp), %rdi                /* result = n * 2^512 / 2^256 */
    lea     940f+KZG_FR_RECORD_R2(%rip), %rsi
    mov     %rbx, %rdx
    call    crypto_kzg_fr_mul
    mov     $CRYPTO_OK, %eax
    LEAVE   RB_SIZE
9:  mov     $CRYPTO_INVALID_ENCODING, %eax
    LEAVE   RB_SIZE
END_FUNCTION crypto_kzg_fr_from_bytes

/*
 * crypto_kzg_fr_from_digest(digest, result) -> status: the 32 big-endian bytes, a
 * number n below 2^256, as n mod r (Fr.ofNat in hashToBlsField).
 */
LOCAL_FUNCTION crypto_kzg_fr_from_digest
    ENTER   RB_SIZE
    .irp i, 0, 1, 2, 3
    mov     24-8*\i(%rdi), %rax
    bswap   %rax
    mov     %rax, RB_N+8*\i(%rsp)
    .endr
    mov     %rsi, %rdx
    lea     RB_N(%rsp), %rdi                /* n * 2^512 / 2^256, with n < 2^256 */
    lea     940f+KZG_FR_RECORD_R2(%rip), %rsi
    call    crypto_kzg_fr_mul
    LEAVE   RB_SIZE
END_FUNCTION crypto_kzg_fr_from_digest

/* crypto_kzg_fr_from_u64(value, result) -> status: encode a little-endian u64 as Fr. */
LOCAL_FUNCTION crypto_kzg_fr_from_u64
    ENTER   RB_SIZE
    mov     (%rdi), %rax
    mov     %rax, RB_N(%rsp)
    xor     %eax, %eax
    mov     %rax, RB_N+8(%rsp)
    mov     %rax, RB_N+16(%rsp)
    mov     %rax, RB_N+24(%rsp)
    mov     %rsi, %rdx
    lea     RB_N(%rsp), %rdi
    lea     940f+KZG_FR_RECORD_R2(%rip), %rsi
    call    crypto_kzg_fr_mul
    mov     $CRYPTO_OK, %eax
    LEAVE   RB_SIZE
END_FUNCTION crypto_kzg_fr_from_u64

/* crypto_kzg_fr_canonical(a, result): write the four little-endian Fr.val limbs. */
LOCAL_FUNCTION crypto_kzg_fr_canonical
    ENTER   RB_SIZE
    xor     %eax, %eax
    mov     %rax, RB_N+8(%rsp)
    mov     %rax, RB_N+16(%rsp)
    mov     %rax, RB_N+24(%rsp)
    add     $1, %eax
    mov     %rax, RB_N(%rsp)
    mov     %rsi, %rdx
    lea     RB_N(%rsp), %rsi                /* a * 1 / 2^256 */
    call    crypto_kzg_fr_mul
    LEAVE   RB_SIZE
END_FUNCTION crypto_kzg_fr_canonical

/* Preserve the downstream constant-pool displacements. */
    .space 16, 0x90

/* crypto_kzg_fr_to_bytes(a, bytes): the 32 big-endian bytes of a (blsFieldToBytes). */
LOCAL_FUNCTION crypto_kzg_fr_to_bytes
    ENTER   RB_SIZE
    mov     %rsi, %rbx
    lea     RB_N(%rsp), %rsi
    call    crypto_kzg_fr_canonical
    .irp i, 0, 1, 2, 3
    mov     RB_N+8*\i(%rsp), %rcx
    bswap   %rcx
    mov     %rcx, 24-8*\i(%rbx)
    .endr
    LEAVE   RB_SIZE
END_FUNCTION crypto_kzg_fr_to_bytes

/* ---------------------------------------------------------------- Roots of unity, bit reversal, FFT (Kzg) */

/*
 * crypto_kzg_roots_of_unity(order, roots): write the natural-order Montgomery
 * powers of 7^((r - 1) / order), with an aligned LE64 input order.
 * The caller establishes that order is a power of two from 2 through 2^32.
 */
.set RU_E, 0
.set RU_W, 32
.set RU_SIZE, 72
LOCAL_FUNCTION crypto_kzg_roots_of_unity
    ENTER   RU_SIZE
    mov     %rsi, %rbx
    mov     (%rdi), %rbp
    bsr     %rbp, %rcx                      /* k = log2 order; e = (r - 1) >> k */
    mov     942f(%rip), %r8
    mov     942f+8(%rip), %r9
    mov     942f+16(%rip), %r10
    mov     942f+24(%rip), %r11
    shrd    %cl, %r9, %r8
    shrd    %cl, %r10, %r9
    shrd    %cl, %r11, %r10
    shr     %cl, %r11
    mov     %r8, RU_E(%rsp)
    mov     %r9, RU_E+8(%rsp)
    mov     %r10, RU_E+16(%rsp)
    mov     %r11, RU_E+24(%rsp)
    lea     975b(%rip), %rdi
    mov     %rbx, %rsi
    call    crypto_kzg_fr_from_u64
    C3      crypto_kzg_fr_pow, %rbx, 0, %rsp, RU_E, %rsp, RU_W
    SET_FR_ONE %rbx, 0                      /* computePowers */
    mov     $1, %r12d
1:  cmp     %rbp, %r12
    jae     9f
    mov     %r12, %rdx
    shl     $5, %rdx
    add     %rbx, %rdx
    lea     -32(%rdx), %rdi
    lea     RU_W(%rsp), %rsi
    call    crypto_kzg_fr_mul
    add     $1, %r12
    jmp     1b
9:  xor     %eax, %eax
    LEAVE   RU_SIZE
END_FUNCTION crypto_kzg_roots_of_unity

    /* Keep the original space before the following function. */
    .p2align 4
987:
    .quad 0
988:
    .quad 1
    .space 48

/*
 * crypto_kzg_fft(vals, n, roots, inverse) -> status: the FFT of the n values at vals,
 * in place (fftField): the bit-reversal permutation, then the stages of
 * fftStages, each pair r < h of a block of 2 h values with the root at m r,
 * for m = n / (2 h). With inverse 1, root i is root (n - i) mod n and each
 * value is divided by n. n and inverse point to little-endian u64s;
 * roots holds the n-th roots of unity.
 */
.set KF_T, 0
.set KF_J, 32
.set KF_I1, 40
.set KF_I2, 48
.set KF_SUM, 56
.set KF_SIZE, 88
LOCAL_FUNCTION crypto_kzg_fft
    ENTER   KF_SIZE
    mov     %rdi, %rbx                      /* vals */
    mov     (%rsi), %rbp                      /* n */
    mov     %rdx, %r12                      /* roots */
    mov     (%rcx), %r13                      /* inverse */
    lea     985f(%rip), %rdx
    call      crypto_kzg_bit_reversal
    xor     %r14d, %r14d                    /* log2 h */
    mov     %rbp, %r15                      /* m */
    shr     $1, %r15
1:  test    %r15, %r15
    jz      5f
    movq    $0, KF_J(%rsp)                  /* pair j < n / 2 */
2:  mov     KF_J(%rsp), %rax
    mov     %r14, %rcx
    mov     %rax, %r9
    shr     %cl, %r9                        /* block b */
    mov     $1, %r8d
    shl     %cl, %r8                        /* h */
    lea     -1(%r8), %r10
    and     %rax, %r10                      /* r = j mod h */
    add     $1, %ecx
    shl     %cl, %r9
    add     %r10, %r9                       /* i1 = 2 h b + r */
    lea     (%r9,%r8), %r11                 /* i2 = i1 + h */
    shl     $5, %r9
    add     %rbx, %r9
    mov     %r9, KF_I1(%rsp)
    shl     $5, %r11
    add     %rbx, %r11
    mov     %r11, KF_I2(%rsp)
    mov     %r15, %rax                      /* root index m r, or (n - m r) mod n */
    imul    %r10, %rax
    test    %r13, %r13
    jz      3f
    mov     %rbp, %rcx
    sub     %rax, %rcx
    lea     -1(%rbp), %rax
    and     %rcx, %rax
3:  shl     $5, %rax                        /* t = x[i2] * root */
    lea     (%r12,%rax), %rsi
    lea     KF_T(%rsp), %rdx
    mov     KF_I2(%rsp), %rdi
    call    crypto_kzg_fr_mul
    mov     KF_I1(%rsp), %rdi               /* x[i2] = x[i1] - t */
    lea     KF_T(%rsp), %rsi
    mov     KF_I2(%rsp), %rdx
    call    crypto_kzg_fr_sub
    mov     KF_I1(%rsp), %rdi               /* x[i1] = x[i1] + t */
    lea     KF_T(%rsp), %rsi
    lea     KF_SUM(%rsp), %rdx
    call    crypto_kzg_fr_add
    mov     KF_I1(%rsp), %rdi
    mov     KF_SUM+0(%rsp), %rax
    mov     %rax, 0(%rdi)
    mov     KF_SUM+8(%rsp), %rax
    mov     %rax, 8(%rdi)
    mov     KF_SUM+16(%rsp), %rax
    mov     %rax, 16(%rdi)
    mov     KF_SUM+24(%rsp), %rax
    mov     %rax, 24(%rdi)
    mov     KF_J(%rsp), %rax
    add     $1, %rax
    mov     %rax, KF_J(%rsp)
    mov     %rbp, %rcx
    shr     $1, %rcx
    cmp     %rcx, %rax
    jb      2b
    add     $1, %r14
    shr     $1, %r15
    jmp     1b
5:  test    %r13, %r13                      /* inverse: times 1 / n */
    jz      9f
    /* With n = 2^k, double 2^(255-k) to encode 1/n in Montgomery form. */
    mov     $63, %ecx
    sub     %r14, %rcx
    mov     $1, %eax
    shl     %cl, %rax
    xor     %edx, %edx
    mov     %rdx, KF_T(%rsp)
    mov     %rdx, KF_T+8(%rsp)
    mov     %rdx, KF_T+16(%rsp)
    mov     %rax, KF_T+24(%rsp)
    lea     KF_T(%rsp), %rdi
    lea     KF_T(%rsp), %rsi
    lea     KF_SUM(%rsp), %rdx
    call    crypto_kzg_fr_add
    xor     %r14d, %r14d
6:  mov     %r14, %rdi
    shl     $5, %rdi
    add     %rbx, %rdi
    lea     KF_SUM(%rsp), %rsi
    lea     KF_T(%rsp), %rdx
    call    crypto_kzg_fr_mul
    mov     %r14, %rdi
    shl     $5, %rdi
    add     %rbx, %rdi
    mov     KF_T+0(%rsp), %rax
    mov     %rax, 0(%rdi)
    mov     KF_T+8(%rsp), %rax
    mov     %rax, 8(%rdi)
    mov     KF_T+16(%rsp), %rax
    mov     %rax, 16(%rdi)
    mov     KF_T+24(%rsp), %rax
    mov     %rax, 24(%rdi)
    add     $1, %r14
    cmp     %rbp, %r14
    jb      6b
9:  xor     %eax, %eax
    LEAVE   KF_SIZE
END_FUNCTION crypto_kzg_fft

/* crypto_kzg_shift_vals(vals, count, factor): vals[i] *= factor^i. Count points to an aligned LE64. */
.set SH_S, 0
.set SH_TMP, 32
.set SH_SIZE, 72
LOCAL_FUNCTION crypto_kzg_shift_vals
    ENTER   SH_SIZE
    mov     %rdi, %rbx
    mov     (%rsi), %rbp
    mov     %rdx, %r12
    SET_FR_ONE %rsp, SH_S
    xor     %r13d, %r13d
1:  cmp     %rbp, %r13
    jae     9f
    mov     %r13, %rdi
    shl     $5, %rdi
    add     %rbx, %rdi
    lea     SH_S(%rsp), %rsi
    lea     SH_TMP(%rsp), %rdx
    call    crypto_kzg_fr_mul
    mov     %r13, %rdi
    shl     $5, %rdi
    add     %rbx, %rdi
    KZG_COPY_16 %rdi, 0, %rsp, SH_TMP, 32
    RMUL    %rsp, SH_TMP, %rsp, SH_S, %r12, 0
    KZG_COPY_16 %rsp, SH_S, %rsp, SH_TMP, 32
    add     $1, %r13
    jmp     1b
9:  xor     %eax, %eax
    LEAVE   SH_SIZE
END_FUNCTION crypto_kzg_shift_vals

/*
 * crypto_kzg_coset_fft(vals, n, roots, inverse): cosetFftField with the shift
 * 7: shiftVals by 7 then the FFT; or the inverse FFT then shiftVals by 1 / 7.
 * n and inverse are in rsi and rcx.
 */
.set CF_F, 0
.set CF_INV, 32
.set CF_N, 64
.set CF_SIZE, 72
LOCAL_FUNCTION crypto_kzg_coset_fft
    ENTER   CF_SIZE
    mov     %rdi, %rbx
    mov     %rsi, %rbp
    mov     %rdx, %r12
    mov     %rcx, %r13
    mov     %rbp, CF_N(%rsp)
    lea     .Lkzg_u64_7(%rip), %rdi
    lea     CF_F(%rsp), %rsi
    call    crypto_kzg_fr_from_u64
    test    %r13, %r13
    jnz     1f
    mov     %rbx, %rdi
    lea     CF_N(%rsp), %rsi
    lea     CF_F(%rsp), %rdx
    call    crypto_kzg_shift_vals
    mov     %rbx, %rdi
    lea     CF_N(%rsp), %rsi
    mov     %r12, %rdx
    lea     987b(%rip), %rcx
    call    crypto_kzg_fft
    jmp     2f
1:  mov     %rbx, %rdi
    lea     CF_N(%rsp), %rsi
    mov     %r12, %rdx
    lea     988b(%rip), %rcx
    call    crypto_kzg_fft
    C2      crypto_kzg_fr_inverse, %rsp, CF_F, %rsp, CF_INV
    mov     %rbx, %rdi
    lea     CF_N(%rsp), %rsi
    lea     CF_INV(%rsp), %rdx
    call    crypto_kzg_shift_vals
2:  LEAVE   CF_SIZE
END_FUNCTION crypto_kzg_coset_fft

/*
 * crypto_kzg_blob_to_poly(bytes, count, poly) -> status: count field
 * elements of 32 big-endian bytes (bytesToBlsFields). CRYPTO_INVALID_ENCODING
 * when one is r or more. Count is a pointer to an aligned LE64 word.
 */
LOCAL_FUNCTION crypto_kzg_blob_to_poly
    ENTER   8
    mov     %rdx, %rbx
    mov     %rdi, %rbp
    mov     (%rsi), %r12
    xor     %r13d, %r13d
1:  cmp     %r12, %r13
    jae     8f
    mov     %r13, %rdi
    shl     $5, %rdi
    lea     (%rbx,%rdi), %rsi
    add     %rbp, %rdi
    call    crypto_kzg_fr_from_bytes
    test    %rax, %rax
    jnz     9f
    add     $1, %r13
    jmp     1b
8:  mov     $CRYPTO_OK, %eax
9:  LEAVE   8
END_FUNCTION crypto_kzg_blob_to_poly

/*
 * crypto_kzg_eval_to_coeff(poly, roots) -> status: the 4096 coefficients of the
 * polynomial of 4096 values, in place (polynomialEvalToCoeff): the inverse
 * FFT of the bit-reversed values. roots receives the 4096-th roots of unity.
 */
LOCAL_FUNCTION crypto_kzg_eval_to_coeff
    ENTER   8
    mov     %rdi, %rbx
    mov     %rsi, %rbp
    mov     %rbp, %rdi
    mov     %rdi, %rsi
    lea     973f(%rip), %rdi
    call    crypto_kzg_roots_of_unity
    mov     %rbx, %rdi
    lea     983f(%rip), %rsi
    lea     985f(%rip), %rdx
    call    crypto_kzg_bit_reversal
    mov     %rbx, %rdi
    lea     983f(%rip), %rsi
    mov     %rbp, %rdx
    lea     988b(%rip), %rcx
    call    crypto_kzg_fft
    LEAVE   8
END_FUNCTION crypto_kzg_eval_to_coeff

/*
 * crypto_kzg_extended_cells(cells, coeff, work): the cells of the 4096
 * coefficients at coeff (cellsOfExtendedEvaluations of extendedEvaluations):
 * zero padding to 8192, the FFT over the 8192-th roots of unity, the
 * bit-reversal permutation, then 32 big-endian bytes per value. work holds
 * 524288 bytes: the values, then the roots.
 */
LOCAL_FUNCTION crypto_kzg_extended_cells
    ENTER   8
    mov     %rdi, %rbx
    mov     %rsi, %rbp
    mov     %rdx, %r12                      /* values */
    lea     262144(%r12), %r13              /* roots */
    mov     %r12, %rdi
    mov     %rbp, %rsi
    mov     $131072, %ecx
    rep movsb
    xor     %eax, %eax
    mov     $131072, %ecx
    rep stosb
    mov     %r13, %rdi
    mov     %rdi, %rsi
    lea     974f(%rip), %rdi
    call    crypto_kzg_roots_of_unity
    mov     %r12, %rdi
    lea     984f(%rip), %rsi
    mov     %r13, %rdx
    lea     987b(%rip), %rcx
    call    crypto_kzg_fft
    mov     %r12, %rdi
    lea     984f(%rip), %rsi
    lea     985f(%rip), %rdx
    call    crypto_kzg_bit_reversal
    xor     %r14d, %r14d
1:  mov     %r14, %rdi
    shl     $5, %rdi
    lea     (%rbx,%rdi), %rsi
    add     %r12, %rdi
    call    crypto_kzg_fr_to_bytes
    add     $1, %r14
    cmp     $8192, %r14
    jb      1b
    LEAVE   8
END_FUNCTION crypto_kzg_extended_cells

/* Jump to label when the scratch at rs holds fewer than CRYPTO_KZG_SCRATCH + n * CRYPTO_KZG_SCRATCH_PER_ENTRY bytes. Uses rax. */
.macro KZG_SCRATCH_CHECK rs, n, label
    mov     \n, %rax
    shl     $13, %rax
    add     $CRYPTO_KZG_SCRATCH, %rax
    cmp     %rax, (\rs)
    jb      \label
.endm

/* crypto_kzg_compute_cells(blob, scratch, cells) -> status: computeCells. work: the polynomial, then 524288 bytes. */
FUNCTION crypto_kzg_compute_cells
    ENTER   8
    mov     %rdi, %rbx
    mov     %rsi, %rbp
    mov     %rdx, %r12
    KZG_SCRATCH_CHECK %rbp, $0, 8f
    lea     8(%rbp), %r13                   /* the polynomial */
    mov     %r13, %rdx
    mov     %rbx, %rdi
    lea     973f(%rip), %rsi
    call    crypto_kzg_blob_to_poly
    test    %eax, %eax
    jnz     9f
    lea     131072(%r13), %r14
    mov     %r13, %rdi
    mov     %r14, %rsi
    call    crypto_kzg_eval_to_coeff
    mov     %r12, %rdi
    mov     %r13, %rsi
    mov     %r14, %rdx
    call    crypto_kzg_extended_cells
    mov     $CRYPTO_OK, %eax
9:  LEAVE   8
8:  mov     $CRYPTO_BUFFER_TOO_SMALL, %eax
    LEAVE   8
END_FUNCTION crypto_kzg_compute_cells

/* ---------------------------------------------------------------- Trusted setup (TrustedSetup.lean) */

/* crypto_kzg_trusted_setup_of_bytes(g1_lagrange, g1_monomial, g2_monomial, settings) -> status: TrustedSetup.ofBytes. */
FUNCTION crypto_kzg_trusted_setup_of_bytes
    ENTER   8
    mov     %rdi, %rbx
    mov     %rsi, %rbp
    mov     %rdx, %r12
    mov     %rcx, %r13
    cmpq    $CRYPTO_KZG_SETUP_G1_SIZE, CRYPTO_BYTES_COUNT(%rbx)     /* the counts */
    jne     8f
    cmpq    $CRYPTO_KZG_SETUP_G1_SIZE, CRYPTO_BYTES_COUNT(%rbp)
    jne     8f
    cmpq    $CRYPTO_KZG_SETUP_G2_SIZE, CRYPTO_BYTES_COUNT(%r12)
    jne     8f
    mov     CRYPTO_BYTES_OFFSET(%rbx), %r14         /* Lagrange point i at rev(i) */
    add     %rbx, %r14
    xor     %r15d, %r15d
1:  mov     %r15, %rax                      /* rev(i), 12 bits */
    xor     %esi, %esi
    mov     $12, %ecx
2:  shl     $1, %rsi
    mov     %rax, %rdx
    and     $1, %edx
    or      %rdx, %rsi
    shr     $1, %rax
    sub     $1, %ecx
    jnz     2b
    imul    $BLS_G1, %rsi, %rsi
    add     %r13, %rsi
    imul    $48, %r15, %rdi
    add     %r14, %rdi
    call    crypto_bls_g1_uncompress
    test    %rax, %rax
    jnz     8f
    add     $1, %r15
    cmp     $4096, %r15
    jb      1b
    mov     CRYPTO_BYTES_OFFSET(%rbp), %r14         /* the monomial points */
    add     %rbp, %r14
    xor     %r15d, %r15d
3:  imul    $BLS_G1, %r15, %rsi
    lea     CRYPTO_KZG_SETTINGS_G1_MONOMIAL(%r13,%rsi), %rsi
    imul    $48, %r15, %rdi
    add     %r14, %rdi
    call    crypto_bls_g1_uncompress
    test    %rax, %rax
    jnz     8f
    add     $1, %r15
    cmp     $4096, %r15
    jb      3b
    mov     CRYPTO_BYTES_OFFSET(%r12), %r14         /* the G2 points */
    add     %r12, %r14
    xor     %r15d, %r15d
4:  imul    $BLS_G2, %r15, %rsi
    lea     CRYPTO_KZG_SETTINGS_G2_MONOMIAL(%r13,%rsi), %rsi
    imul    $96, %r15, %rdi
    add     %r14, %rdi
    call    crypto_bls_g2_uncompress
    test    %rax, %rax
    jnz     8f
    add     $1, %r15
    cmp     $65, %r15
    jb      4b
    mov     $CRYPTO_OK, %eax
    LEAVE   8
8:  mov     $CRYPTO_KZG_INVALID_TRUSTED_SETUP, %eax
    LEAVE   8
END_FUNCTION crypto_kzg_trusted_setup_of_bytes

/* ---------------------------------------------------------------- Challenges and point checks (Core.lean) */

/*
 * crypto_kzg_validate_g1(bytes, point) -> status: validateKzgG1Point: the
 * point at infinity for 0xC0 followed by 47 zero bytes, else
 * crypto_bls_key_validate_point. CRYPTO_INVALID_PUBLIC_KEY otherwise.
 */
LOCAL_FUNCTION crypto_kzg_validate_g1
    ENTER   8
    mov     %rdi, %rbx
    mov     %rsi, %rbp
    cmpb    $0xC0, (%rbx)
    jne     1f
    TAIL_ZERO %rbx, 48
    jnz     1f
    G1_ZERO %rbp, 0
    mov     $CRYPTO_OK, %eax
    LEAVE   8
1:  mov     %rbx, %rdi
    mov     %rbp, %rsi
    call    crypto_bls_key_validate_point
    LEAVE   8
END_FUNCTION crypto_kzg_validate_g1

/*
 * crypto_kzg_challenge(blob, commitment, scratch, result): computeChallenge.
 * SHA-256 of "FSBLOBVERIFY_V1_" || I2OSP(4096, 16) || blob || commitment, as
 * a number mod r. The size word precedes the transcript ByteList and digest.
 */
.set CH_DIGEST, 131200
LOCAL_FUNCTION crypto_kzg_challenge
    ENTER   8
    cmpq    $CRYPTO_KZG_CHALLENGE_SCRATCH, (%rdx)
    jb      2f
    mov     %rcx, %rbx
    mov     %rdi, %rbp
    mov     %rsi, %r12
    lea     8(%rdx), %r13
    movq    $CH_DIGEST, (%r13)              /* size, offset 24, count 131152 */
    movq    $24, 8(%r13)
    movq    $131152, 16(%r13)
    mov     945f(%rip), %rax
    mov     %rax, 24(%r13)
    mov     945f+8(%rip), %rax
    mov     %rax, 32(%r13)
    movq    $0, 40(%r13)                    /* I2OSP(4096, 16): byte 14 is 0x10 */
    movabs  $0x0010000000000000, %rax
    mov     %rax, 48(%r13)
    lea     56(%r13), %rdi                  /* the blob, then the commitment */
    mov     %rbp, %rsi
    mov     $131072, %ecx
    rep movsb
    mov     %r12, %rsi
    mov     $48, %ecx
    rep movsb
    mov     %r13, %rdi
    lea     CH_DIGEST(%r13), %rsi
    CALL_GLOBAL crypto_sha256
    mov     %rbx, %rsi
    lea     CH_DIGEST(%r13), %rdi
    call    crypto_kzg_fr_from_digest
    jmp     3f
2:  mov     $CRYPTO_BUFFER_TOO_SMALL, %eax
3:  LEAVE   8
END_FUNCTION crypto_kzg_challenge

/*
 * crypto_kzg_compute_challenge(blob, commitment, scratch, challenge) ->
 * status: computeChallengeExport. work: the polynomial, then the point, then
 * the challenge work.
 */
.set CC_POINT, 131072
.set CC_FR, 131216
.set CC_WORK, 131248
FUNCTION crypto_kzg_compute_challenge
    ENTER   8
    mov     %rdi, %rbx
    mov     %rsi, %rbp
    mov     %rdx, %r12
    mov     %rcx, %r13
    KZG_SCRATCH_CHECK %r12, $0, 7f
    lea     8(%r12), %r14                   /* work */
    mov     %r14, %rdx
    mov     %rbx, %rdi
    lea     973f(%rip), %rsi
    call    crypto_kzg_blob_to_poly
    test    %eax, %eax
    jnz     9f
    mov     %rbp, %rdi
    lea     CC_POINT(%r14), %rsi
    call    crypto_kzg_validate_g1
    test    %rax, %rax
    jnz     8f
    lea     CC_FR(%r14), %rcx
    mov     %rbx, %rdi
    mov     %rbp, %rsi
    lea     CC_WORK(%r14), %rdx
    movq    $CRYPTO_KZG_CHALLENGE_SCRATCH, (%rdx)
    call    crypto_kzg_challenge
    C2      crypto_kzg_fr_to_bytes, %r14, CC_FR, %r13, 0
    mov     $CRYPTO_OK, %eax
9:  LEAVE   8
7:  mov     $CRYPTO_BUFFER_TOO_SMALL, %eax
    LEAVE   8
8:  mov     $CRYPTO_KZG_INVALID_COMMITMENT, %eax
    LEAVE   8
END_FUNCTION crypto_kzg_compute_challenge

/* ---------------------------------------------------------------- Linear combinations and evaluation (Core.lean, Polynomials.lean) */

/* The generator of G1 as a G1 point at od(rd). Uses rax, rcx, rdx. */
.macro G1_GEN rd, od
    lea     904f(%rip), %rax
    COPY    \rd, \od, %rax, 0, 96
    SET_ONE \rd, \od + 96
.endm

/* The generator of G2 as a G2 point at od(rd). Uses rax, rcx, rdx. */
.macro G2_GEN rd, od
    lea     905f(%rip), %rax
    COPY    \rd, \od, %rax, 0, 192
    SET_ONE \rd, \od + 192
    ZERO    \rd, \od + 240, 48
.endm

/*
 * crypto_kzg_g1_lincomb(result, points, scalars, n, work): the sum of
 * scalars[j] times points[j] (g1LincombPoints), the point of G1.msm:
 * Pippenger's method with windows of c bits, from the top window down, the
 * point at infinity for n = 0 or all scalars 0. c is the width from 1 to 8
 * with the fewest additions, ceil(bits / c) (n + 2 (2^c - 1)), the smallest
 * on a tie; 8 for the 4096 points of a blob, the steps of G1.msm. n in rcx.
 * work holds 32 n + 37296 bytes: the values of the scalars, the 2^c buckets,
 * then the sum, the running sum and the partial sum.
 */
.set LC_NW, 0
.set LC_KK, 8
.set LC_J, 16
.set LC_SUM, 24
.set LC_C, 32
.set LC_SIZE, 40
LOCAL_FUNCTION crypto_kzg_g1_lincomb
    ENTER   LC_SIZE
    mov     %rdi, %rbx                      /* result */
    mov     %rsi, %rbp                      /* points */
    mov     %rdx, %r12                      /* scalars */
    mov     %rcx, %r13                      /* n */
    mov     %r8, %r14                       /* work: the values */
    test    %r13, %r13
    jz      8f
    xor     %r15d, %r15d                    /* vals = the values of the scalars */
1:  mov     %r15, %rdi
    shl     $5, %rdi
    lea     (%r14,%rdi), %rsi
    add     %r12, %rdi
    call    crypto_kzg_fr_canonical
    add     $1, %r15
    cmp     %r13, %r15
    jb      1b
    xor     %r8d, %r8d                      /* msmMaxBits */
    xor     %r15d, %r15d
2:  mov     %r15, %r9
    shl     $5, %r9
    add     %r14, %r9
    mov     $192, %r10d
    mov     24(%r9), %rax
    test    %rax, %rax
    jnz     3f
    mov     $128, %r10d
    mov     16(%r9), %rax
    test    %rax, %rax
    jnz     3f
    mov     $64, %r10d
    mov     8(%r9), %rax
    test    %rax, %rax
    jnz     3f
    xor     %r10d, %r10d
    mov     (%r9), %rax
    test    %rax, %rax
    jz      4f
3:  bsr     %rax, %rax
    lea     1(%r10,%rax), %rax
    cmp     %r8, %rax
    cmova   %rax, %r8
4:  add     $1, %r15
    cmp     %r13, %r15
    jb      2b
    test    %r8, %r8
    jz      8f
    mov     $-1, %r10                       /* c: the fewest additions, ceil(bits / c) (n + 2 (2^c - 1)) */
    xor     %r11d, %r11d
    mov     $1, %ecx
60: lea     -1(%r8,%rcx), %rax
    xor     %edx, %edx
    div     %rcx
    mov     $1, %edx
    shl     %cl, %rdx
    sub     $1, %rdx
    add     %rdx, %rdx
    add     %r13, %rdx
    imul    %rdx, %rax
    cmp     %r10, %rax
    jae     61f
    mov     %rax, %r10
    mov     %rcx, %r11
61: add     $1, %rcx
    cmp     $8, %rcx
    jbe     60b
    mov     %r11, LC_C(%rsp)
    lea     -1(%r8,%r11), %rax              /* nW = ceil(bits / c) */
    xor     %edx, %edx
    div     %r11
    mov     %rax, LC_NW(%rsp)
    mov     %r13, %r15                      /* the buckets */
    shl     $5, %r15
    add     %r14, %r15
    lea     256*BLS_G1(%r15), %rsi          /* the sum, then the running and partial sums */
    mov     %rsi, LC_SUM(%rsp)
    G1_ZERO %rsi, 0
    movq    $0, LC_KK(%rsp)
5:  mov     LC_C(%rsp), %rcx                /* buckets 1 to 2^c - 1 at infinity */
    mov     $1, %eax
    shl     %cl, %rax
    mov     %rax, LC_J(%rsp)
    mov     $1, %edi
6:  imul    $BLS_G1, %rdi, %rsi
    add     %r15, %rsi
    G1_ZERO %rsi, 0
    add     $1, %rdi
    cmp     LC_J(%rsp), %rdi
    jb      6b
    movq    $0, LC_J(%rsp)                  /* msmBuckets */
7:  mov     LC_J(%rsp), %rax
    mov     LC_NW(%rsp), %rcx               /* k = nW - 1 - kk */
    sub     LC_KK(%rsp), %rcx
    sub     $1, %rcx
    shl     $5, %rax
    add     %r14, %rax
    imul    LC_C(%rsp), %rcx                /* digit k of vals[j]: its bits from c k */
    mov     %rcx, %rdx
    shr     $6, %rdx
    and     $63, %ecx
    mov     (%rax,%rdx,8), %r9
    shr     %cl, %r9
    cmp     $3, %rdx
    jae     74f
    mov     %rcx, %r10
    add     LC_C(%rsp), %r10
    cmp     $64, %r10
    jbe     74f
    mov     8(%rax,%rdx,8), %r10            /* the bits from the next limb */
    neg     %ecx
    shl     %cl, %r10
    or      %r10, %r9
74: mov     LC_C(%rsp), %rcx
    mov     $1, %eax
    shl     %cl, %rax
    sub     $1, %rax
    and     %r9, %rax
    test    %eax, %eax
    jz      70f
    imul    $BLS_G1, %rax, %rdi
    add     %r15, %rdi
    mov     %rdi, %rdx
    imul    $BLS_G1, LC_J(%rsp), %rsi
    add     %rbp, %rsi
    CALL_GLOBAL crypto_bls_g1_add
70: mov     LC_J(%rsp), %rax
    add     $1, %rax
    mov     %rax, LC_J(%rsp)
    cmp     %r13, %rax
    jb      7b
    mov     LC_SUM(%rsp), %rsi              /* msmRunning: from bucket 2^c - 1 down to 1 */
    G1_ZERO %rsi, BLS_G1
    G1_ZERO %rsi, 2 * BLS_G1
    mov     LC_C(%rsp), %rcx
    mov     $1, %eax
    shl     %cl, %rax
    sub     $1, %rax
    mov     %rax, LC_J(%rsp)
71: mov     LC_SUM(%rsp), %rdi
    add     $BLS_G1, %rdi
    mov     %rdi, %rdx
    imul    $BLS_G1, LC_J(%rsp), %rsi
    add     %r15, %rsi
    CALL_GLOBAL crypto_bls_g1_add           /* running += B_v */
    mov     LC_SUM(%rsp), %rdi
    lea     2*BLS_G1(%rdi), %rdx
    lea     BLS_G1(%rdi), %rsi
    mov     %rdx, %rdi
    CALL_GLOBAL crypto_bls_g1_add           /* partial += running */
    subq    $1, LC_J(%rsp)
    jnz     71b
    cmpq    $0, LC_KK(%rsp)                 /* msmCombine: c doublings, except for the first window */
    je      73f
    mov     LC_C(%rsp), %rax
    mov     %rax, LC_J(%rsp)
72: mov     LC_SUM(%rsp), %rdi
    lea     BLS_G1(%rdi), %rsi
    call    crypto_bls_g1_double
    mov     LC_SUM(%rsp), %r8
    COPY    %r8, 0, %r8, BLS_G1, 144
    subq    $1, LC_J(%rsp)
    jnz     72b
73: mov     LC_SUM(%rsp), %rdi
    lea     2*BLS_G1(%rdi), %rsi
    mov     %rdi, %rdx
    CALL_GLOBAL crypto_bls_g1_add
    mov     LC_KK(%rsp), %rax
    add     $1, %rax
    mov     %rax, LC_KK(%rsp)
    cmp     LC_NW(%rsp), %rax
    jb      5b
    mov     LC_SUM(%rsp), %rsi
    COPY    %rbx, 0, %rsi, 0, BLS_G1
    LEAVE   LC_SIZE
8:  G1_ZERO %rbx, 0
    LEAVE   LC_SIZE
END_FUNCTION crypto_kzg_g1_lincomb

/* crypto_kzg_domain(domain): the bit-reversed 4096-th roots of unity (rootsOfUnityBrp 4096). */
LOCAL_FUNCTION crypto_kzg_domain
    ENTER   8
    mov     %rdi, %rbx
    mov     %rdi, %rsi
    lea     973f(%rip), %rdi
    call    crypto_kzg_roots_of_unity
    mov     %rbx, %rdi
    lea     983f(%rip), %rsi
    lea     985f(%rip), %rdx
    call    crypto_kzg_bit_reversal
    LEAVE   8
END_FUNCTION crypto_kzg_domain

/*
 * crypto_kzg_evaluate(z, poly, work, result): p(z) for the 4096 values at
 * poly (evaluatePolynomialInEvaluationForm): value i when z is point i of
 * the domain, else (z^4096 - 1) / 4096 times the sum of p_i d_i / (z - d_i).
 * work holds 393216 bytes: the domain, z - d_i, then the inverses. z is not
 * in work. Return CRYPTO_OK.
 */
.set EV_T, 0
.set EV_I, 32
.set EV_E, 40
.set EV_SIZE, 72
LOCAL_FUNCTION crypto_kzg_evaluate
    ENTER   EV_SIZE
    mov     %rcx, %rbx
    mov     %rsi, %rbp
    mov     %rdi, %r12
    mov     %rdx, %r13                      /* the domain */
    lea     131072(%r13), %r14              /* z - d_i */
    lea     262144(%r13), %r15              /* the inverses */
    mov     %r13, %rdi
    call    crypto_kzg_domain
    xor     %eax, %eax                      /* z in the domain: its value */
    mov     %rax, EV_I(%rsp)
1:  mov     EV_I(%rsp), %rsi
    shl     $5, %rsi
    add     %r13, %rsi
    EQUAL   %rsi, 0, %r12, 0, 32
    jne     2f
    mov     EV_I(%rsp), %rsi
    shl     $5, %rsi
    add     %rbp, %rsi
    COPY    %rbx, 0, %rsi, 0, 32
    jmp     5f
2:  mov     EV_I(%rsp), %rcx
    add     $1, %rcx
    mov     %rcx, EV_I(%rsp)
    cmp     $4096, %rcx
    jb      1b
    movq    $0, EV_I(%rsp)
3:  mov     EV_I(%rsp), %rdx
    shl     $5, %rdx
    lea     (%r13,%rdx), %rsi
    add     %r14, %rdx
    mov     %r12, %rdi
    call    crypto_kzg_fr_sub
    mov     EV_I(%rsp), %rcx
    add     $1, %rcx
    mov     %rcx, EV_I(%rsp)
    cmp     $4096, %rcx
    jb      3b
    mov     %r15, %rdx
    mov     %r14, %rdi
    lea     973f(%rip), %rsi
    call    crypto_kzg_batch_inverse
    ZERO    %rbx, 0, 32
    movq    $0, EV_I(%rsp)
4:  mov     EV_I(%rsp), %rax                /* acc += p_i d_i inv_i */
    shl     $5, %rax
    lea     EV_T(%rsp), %rdx
    lea     (%rbp,%rax), %rdi
    lea     (%r13,%rax), %rsi
    call    crypto_kzg_fr_mul
    mov     EV_I(%rsp), %rax
    shl     $5, %rax
    lea     EV_T(%rsp), %rdi
    lea     (%r15,%rax), %rsi
    lea     EV_E(%rsp), %rdx
    call    crypto_kzg_fr_mul
    C3      crypto_kzg_fr_add, %rbx, 0, %rsp, EV_E, %rsp, EV_T
    .irp i, 0, 8, 16, 24
    mov     EV_T+\i(%rsp), %rax
    mov     %rax, \i(%rbx)
    .endr
    mov     EV_I(%rsp), %rcx
    add     $1, %rcx
    mov     %rcx, EV_I(%rsp)
    cmp     $4096, %rcx
    jb      4b
    movq    $4096, EV_E(%rsp)               /* r = z^4096 - 1 */
    movq    $0, EV_E+8(%rsp)
    movq    $0, EV_E+16(%rsp)
    movq    $0, EV_E+24(%rsp)
    C3      crypto_kzg_fr_pow, %r12, 0, %rsp, EV_E, %rsp, EV_T
    lea     EV_T(%rsp), %rdi
    mov     %r13, %rsi
    lea     EV_E(%rsp), %rdx
    call    crypto_kzg_fr_sub
    RMUL    %rsp, EV_T, %rbx, 0, %rsp, EV_E        /* acc r / 4096 */
    /* 1 / 4096 in Montgomery form is 2^256 / 4096 = 2^244. */
    xor     %eax, %eax
    mov     %rax, EV_E(%rsp)
    mov     %rax, EV_E+8(%rsp)
    mov     %rax, EV_E+16(%rsp)
    mov     $1, %eax
    shl     $52, %rax
    mov     %rax, EV_E+24(%rsp)
    RMUL    %rbx, 0, %rsp, EV_T, %rsp, EV_E
5:  xor     %eax, %eax
    LEAVE   EV_SIZE
END_FUNCTION crypto_kzg_evaluate

/* Retain the checked linked placement of subsequent routines and the shared pool. */
    .space 17, 0x90

/*
 * crypto_kzg_quotient_in_domain(z, poly, y, work, result): the quotient at the
 * domain point z (computeQuotientEvalWithinDomain): the sum over the points
 * d_i != z of (p_i - y) d_i / (z (z - d_i)). work holds 393216 bytes. z and
 * y are not in work. Batch inversion maps a zero denominator to zero,
 * so the matching point contributes zero. Return CRYPTO_OK.
 */
.set QD_T, 0
.set QD_I, 32
.set QD_SUM, 40
.set QD_SIZE, 72
LOCAL_FUNCTION crypto_kzg_quotient_in_domain
    ENTER   QD_SIZE
    mov     %r8, %rbx
    mov     %rdi, %rbp                      /* z */
    mov     %rsi, %r12                      /* poly */
    mov     %rdx, %r13                      /* y */
    mov     %rcx, %r14                       /* the domain */
    lea     131072(%r14), %r15              /* z (z - d_i), then the inverses at 262144 */
    mov     %r14, %rdi
    call    crypto_kzg_domain
    movq    $0, QD_I(%rsp)
1:  mov     QD_I(%rsp), %rax
    shl     $5, %rax
    lea     (%r14,%rax), %rsi
    lea     QD_T(%rsp), %rdx
    mov     %rbp, %rdi
    call    crypto_kzg_fr_sub
    mov     QD_I(%rsp), %rax
    shl     $5, %rax
    mov     %rbp, %rdi
    lea     QD_T(%rsp), %rsi
    lea     (%r15,%rax), %rdx
    call    crypto_kzg_fr_mul
    mov     QD_I(%rsp), %rcx
    add     $1, %rcx
    mov     %rcx, QD_I(%rsp)
    cmp     $4096, %rcx
    jb      1b
    lea     262144(%r14), %rdx
    mov     %r15, %rdi
    lea     973f(%rip), %rsi
    call    crypto_kzg_batch_inverse
    xor     %eax, %eax
    .irp i, 0, 8, 16, 24
    mov     %rax, \i(%rbx)
    .endr
    movq    $0, QD_I(%rsp)
2:  mov     QD_I(%rsp), %rdi
    shl     $5, %rdi
    add     %r12, %rdi
    lea     QD_T(%rsp), %rdx
    mov     %r13, %rsi
    call    crypto_kzg_fr_sub
    mov     QD_I(%rsp), %rsi
    shl     $5, %rsi
    add     %r14, %rsi
    lea     QD_T(%rsp), %rdi
    lea     QD_SUM(%rsp), %rdx
    call    crypto_kzg_fr_mul
    mov     QD_I(%rsp), %rsi
    shl     $5, %rsi
    lea     262144(%r14,%rsi), %rsi
    lea     QD_SUM(%rsp), %rdi
    lea     QD_T(%rsp), %rdx
    call    crypto_kzg_fr_mul
    C3      crypto_kzg_fr_add, %rbx, 0, %rsp, QD_T, %rsp, QD_SUM
    .irp i, 0, 8, 16, 24
    mov     QD_SUM+\i(%rsp), %rax
    mov     %rax, \i(%rbx)
    .endr
    mov     QD_I(%rsp), %rcx
    add     $1, %rcx
    mov     %rcx, QD_I(%rsp)
    cmp     $4096, %rcx
    jb      2b
    xor     %eax, %eax
    LEAVE   QD_SIZE
END_FUNCTION crypto_kzg_quotient_in_domain
/* Preserve the linked offsets to the shared KZG literal pool. */
    .space 60

/*
 * crypto_kzg_proof_impl(settings, poly, z, work, proof, y): computeKzgProofImpl:
 * y = p(z), the quotient q_i = (p_i - y) / (d_i - z), or the quotient in the
 * domain where d_i = z, and the proof, the sum of q_i times Lagrange point i.
 * proof is a G1 point, y an element of Fr. work holds 1310720 bytes. z, the
 * outputs and poly are not in work.
 */
.set PI_DOMAIN, 0
.set PI_SHIFT, 131072
.set PI_DEN, 262144
.set PI_INV, 393216
.set PI_Q, 524288
.set PI_WORK, 655360
.set PI_I, 0
LOCAL_FUNCTION crypto_kzg_proof_impl
    ENTER   8
    mov     %rdi, %rbx                      /* settings */
    mov     %rsi, %rbp                      /* poly */
    mov     %rdx, %r12                      /* z */
    mov     %rcx, %r13                      /* work */
    mov     %r8, %r14                       /* proof */
    mov     %r9, %r15                       /* y */
    mov     %r15, %rcx
    mov     %rbp, %rsi
    mov     %r12, %rdi
    lea     PI_WORK(%r13), %rdx
    movq    $393216, (%rdx)               /* scratch size */
    call    crypto_kzg_evaluate
    mov     %r13, %rdi
    call    crypto_kzg_domain
    movq    $0, PI_I(%rsp)
1:  mov     PI_I(%rsp), %rax                /* p_i - y, and d_i - z */
    shl     $5, %rax
    lea     (%rbp,%rax), %rdi
    mov     %r15, %rsi
    lea     PI_SHIFT(%r13,%rax), %rdx
    call    crypto_kzg_fr_sub
    mov     PI_I(%rsp), %rax
    shl     $5, %rax
    lea     (%r13,%rax), %rdi
    mov     %r12, %rsi
    lea     PI_DEN(%r13,%rax), %rdx
    call    crypto_kzg_fr_sub
    mov     PI_I(%rsp), %rax
    add     $1, %rax
    mov     %rax, PI_I(%rsp)
    cmp     $4096, %rax
    jb      1b
    lea     PI_INV(%r13), %rdx
    lea     PI_DEN(%r13), %rdi
    lea     973f(%rip), %rsi
    call    crypto_kzg_batch_inverse
    movq    $0, PI_I(%rsp)
2:  mov     PI_I(%rsp), %rax
    shl     $5, %rax
    lea     PI_DEN(%r13,%rax), %rsi
    IS_ZERO %rsi, 0, 32
    jnz     3f
    mov     PI_I(%rsp), %rax                /* z is the domain point d_i */
    shl     $5, %rax
    lea     PI_Q(%r13,%rax), %r8
    lea     (%r13,%rax), %rdi
    mov     %rbp, %rsi
    mov     %r15, %rdx
    lea     PI_WORK(%r13), %rcx
    movq    $393216, (%rcx)               /* scratch size */
    call    crypto_kzg_quotient_in_domain
    jmp     4f
3:  mov     PI_I(%rsp), %rax
    shl     $5, %rax
    lea     PI_Q(%r13,%rax), %rdx
    lea     PI_SHIFT(%r13,%rax), %rdi
    lea     PI_INV(%r13,%rax), %rsi
    call    crypto_kzg_fr_mul
4:  mov     PI_I(%rsp), %rax
    add     $1, %rax
    mov     %rax, PI_I(%rsp)
    cmp     $4096, %rax
    jb      2b
    mov     %r14, %rdi
    lea     CRYPTO_KZG_SETTINGS_G1_LAGRANGE(%rbx), %rsi
    lea     PI_Q(%r13), %rdx
    mov     $4096, %ecx
    lea     PI_WORK(%r13), %r8
    call    crypto_kzg_g1_lincomb
    LEAVE   8
END_FUNCTION crypto_kzg_proof_impl

/*
 * crypto_kzg_verify_impl(s, area, valid): verifyKzgProofWith: the u64 1 when
 * e(C - [y], -[1]) e(proof, [s] - [z]) = 1, else 0. s is a G2 point. area
 * holds C, the proof (G1 points), z and y, then 5872 bytes of work.
 */
.set VI_C, 0
.set VI_P, 144
.set VI_Z, 288
.set VI_Y, 320
.set VI_K, 352
.set VI_PAIRS, 384
.set VI_WORK, 1256
LOCAL_FUNCTION crypto_kzg_verify_impl
    ENTER   8
    mov     %rdi, %rbx
    mov     %rsi, %rbp
    mov     %rdx, %r12
    lea     VI_PAIRS(%rbp), %r13            /* pair 1: (C - [y], -[1]) */
    C2      crypto_kzg_fr_neg, %rbp, VI_Y, %rbp, VI_WORK
    C2      crypto_kzg_fr_canonical, %rbp, VI_WORK, %rbp, VI_K
    G1_GEN  %r13, 8
    C3      crypto_bls_g1_mul, %r13, 8, %rbp, VI_K, %rbp, VI_WORK
    G3      crypto_bls_g1_add, %rbp, VI_C, %rbp, VI_WORK, %r13, 8
    G2_GEN  %r13, 152
    C2      crypto_bls_fp2_neg_legacy, %r13, 152+96, %r13, 152+96
    COPY    %r13, 440, %rbp, VI_P, BLS_G1   /* pair 2: (proof, [s] - [z]) */
    C2      crypto_kzg_fr_neg, %rbp, VI_Z, %rbp, VI_WORK
    C2      crypto_kzg_fr_canonical, %rbp, VI_WORK, %rbp, VI_K
    G2_GEN  %r13, 584
    C3      crypto_bls_g2_mul, %r13, 584, %rbp, VI_K, %rbp, VI_WORK
    C3      crypto_bls_g2_add, %rbx, 0, %rbp, VI_WORK, %r13, 584
    movq    $2, (%r13)
    mov     %r13, %rdi
    lea     VI_WORK(%rbp), %rsi
    mov     %r12, %rdx
    call    crypto_bls_pairing_check
    LEAVE   8
END_FUNCTION crypto_kzg_verify_impl

/* ---------------------------------------------------------------- Blob functions (Core.lean) */

/* crypto_kzg_blob_to_kzg_commitment(settings, blob, scratch, commitment) -> status: blobToKzgCommitment. */
.set BC_POINT, 131072
.set BC_WORK, 131216
FUNCTION crypto_kzg_blob_to_kzg_commitment
    ENTER   8
    mov     %rdi, %rbx
    mov     %rsi, %rbp
    mov     %rdx, %r12
    mov     %rcx, %r13
    KZG_SCRATCH_CHECK %r12, $0, 8f
    lea     8(%r12), %r14
    mov     %r14, %rdx
    mov     %rbp, %rdi
    lea     973f(%rip), %rsi
    call    crypto_kzg_blob_to_poly
    test    %eax, %eax
    jnz     9f
    lea     BC_POINT(%r14), %rdi
    lea     CRYPTO_KZG_SETTINGS_G1_LAGRANGE(%rbx), %rsi
    mov     %r14, %rdx
    mov     $4096, %ecx
    lea     BC_WORK(%r14), %r8
    call    crypto_kzg_g1_lincomb
    G2      crypto_bls_g1_compress, %r14, BC_POINT, %r13, 0
    mov     $CRYPTO_OK, %eax
9:  LEAVE   8
8:  mov     $CRYPTO_BUFFER_TOO_SMALL, %eax
    LEAVE   8
END_FUNCTION crypto_kzg_blob_to_kzg_commitment

/* crypto_kzg_compute_kzg_proof(settings, blob, z, scratch, proof, y) -> status: computeKzgProof. */
.set KP_Z, 131072
.set KP_Y, 131104
.set KP_POINT, 131136
.set KP_WORK, 131280
FUNCTION crypto_kzg_compute_kzg_proof
    ENTER   8
    mov     %rdi, %rbx
    mov     %rsi, %rbp
    mov     %rdx, %r12
    mov     %rcx, %r13
    mov     %r8, %r14
    mov     %r9, %r15
    KZG_SCRATCH_CHECK %r13, $0, 8f
    add     $8, %r13                        /* work */
    mov     %r13, %rdx
    mov     %rbp, %rdi
    lea     973f(%rip), %rsi
    call    crypto_kzg_blob_to_poly
    test    %eax, %eax
    jnz     9f
    lea     KP_Z(%r13), %rsi
    mov     %r12, %rdi
    call    crypto_kzg_fr_from_bytes
    test    %rax, %rax
    jnz     9f
    mov     %rbx, %rdi
    mov     %r13, %rsi
    lea     KP_Z(%r13), %rdx
    lea     KP_WORK(%r13), %rcx
    lea     KP_POINT(%r13), %r8
    lea     KP_Y(%r13), %r9
    call    crypto_kzg_proof_impl
    G2      crypto_bls_g1_compress, %r13, KP_POINT, %r14, 0
    C2      crypto_kzg_fr_to_bytes, %r13, KP_Y, %r15, 0
    mov     $CRYPTO_OK, %eax
9:  LEAVE   8
8:  mov     $CRYPTO_BUFFER_TOO_SMALL, %eax
    LEAVE   8
END_FUNCTION crypto_kzg_compute_kzg_proof

/*
 * crypto_kzg_verify_kzg_proof(settings, commitment, z, y, proof, scratch, valid)
 * -> status: verifyKzgProof. valid, the seventh argument, is on the stack.
 */
FUNCTION crypto_kzg_verify_kzg_proof
    ENTER   8
    mov     %rdi, %rbx
    mov     %rsi, %rbp
    mov     %rdx, %r12
    mov     %rcx, %r13
    mov     %r8, %r14
    mov     %r9, %r15
    KZG_SCRATCH_CHECK %r15, $0, 8f
    add     $8, %r15                        /* the area of crypto_kzg_verify_impl */
    C2      crypto_kzg_validate_g1, %rbp, 0, %r15, VI_C
    test    %rax, %rax
    jnz     5f
    C2      crypto_kzg_validate_g1, %r14, 0, %r15, VI_P
    test    %rax, %rax
    jnz     6f
    C2      crypto_kzg_fr_from_bytes, %r12, 0, %r15, VI_Z
    test    %rax, %rax
    jnz     9f
    C2      crypto_kzg_fr_from_bytes, %r13, 0, %r15, VI_Y
    test    %rax, %rax
    jnz     9f
    lea     CRYPTO_KZG_SETTINGS_G2_MONOMIAL+BLS_G2(%rbx), %rdi     /* [s] */
    mov     %r15, %rsi
    mov     64(%rsp), %rdx                  /* valid */
    call    crypto_kzg_verify_impl
    mov     $CRYPTO_OK, %eax
9:  LEAVE   8
8:  mov     $CRYPTO_BUFFER_TOO_SMALL, %eax
    LEAVE   8
5:  mov     $CRYPTO_KZG_INVALID_COMMITMENT, %eax
    LEAVE   8
6:  mov     $CRYPTO_KZG_INVALID_PROOF, %eax
    LEAVE   8
END_FUNCTION crypto_kzg_verify_kzg_proof

/* crypto_kzg_compute_blob_kzg_proof(settings, blob, commitment, scratch, proof) -> status: computeBlobKzgProof. */
FUNCTION crypto_kzg_compute_blob_kzg_proof
    ENTER   8
    mov     %rdi, %rbx
    mov     %rsi, %rbp
    mov     %rdx, %r12
    mov     %rcx, %r13
    mov     %r8, %r14
    KZG_SCRATCH_CHECK %r13, $0, 8f
    add     $8, %r13
    mov     %r12, %rdi                      /* bytesToKzgCommitment */
    lea     KP_POINT(%r13), %rsi
    call    crypto_kzg_validate_g1
    test    %rax, %rax
    jnz     7f
    mov     %r13, %rdx
    mov     %rbp, %rdi
    lea     973f(%rip), %rsi
    call    crypto_kzg_blob_to_poly
    test    %eax, %eax
    jnz     9f
    lea     KP_Z(%r13), %rcx                /* z = the challenge */
    mov     %rbp, %rdi
    mov     %r12, %rsi
    lea     KP_WORK(%r13), %rdx
    movq    $CRYPTO_KZG_CHALLENGE_SCRATCH, (%rdx)
    call    crypto_kzg_challenge
    mov     %rbx, %rdi
    mov     %r13, %rsi
    lea     KP_Z(%r13), %rdx
    lea     KP_WORK(%r13), %rcx
    lea     KP_POINT(%r13), %r8
    lea     KP_Y(%r13), %r9
    call    crypto_kzg_proof_impl
    G2      crypto_bls_g1_compress, %r13, KP_POINT, %r14, 0
    mov     $CRYPTO_OK, %eax
9:  LEAVE   8
8:  mov     $CRYPTO_BUFFER_TOO_SMALL, %eax
    LEAVE   8
7:  mov     $CRYPTO_KZG_INVALID_COMMITMENT, %eax
    LEAVE   8
END_FUNCTION crypto_kzg_compute_blob_kzg_proof

/* crypto_kzg_verify_blob_kzg_proof(settings, blob, commitment, proof, scratch, valid) -> status: verifyBlobKzgProof. */
.set VB_AREA, 131072
.set VB_WORK, 138240
FUNCTION crypto_kzg_verify_blob_kzg_proof
    ENTER   8
    mov     %rdi, %rbx
    mov     %rsi, %rbp
    mov     %rdx, %r12
    mov     %rcx, %r13
    mov     %r8, %r14
    mov     %r9, %r15
    KZG_SCRATCH_CHECK %r14, $0, 8f
    add     $8, %r14
    C2      crypto_kzg_validate_g1, %r12, 0, %r14, VB_AREA+VI_C
    test    %rax, %rax
    jnz     5f
    mov     %r14, %rdx
    mov     %rbp, %rdi
    lea     973f(%rip), %rsi
    call    crypto_kzg_blob_to_poly
    test    %eax, %eax
    jnz     9f
    lea     VB_AREA+VI_Z(%r14), %rcx        /* z = the challenge, y = p(z) */
    mov     %rbp, %rdi
    mov     %r12, %rsi
    lea     VB_WORK(%r14), %rdx
    movq    $CRYPTO_KZG_CHALLENGE_SCRATCH, (%rdx)
    call    crypto_kzg_challenge
    lea     VB_AREA+VI_Y(%r14), %rcx
    mov     %r14, %rsi
    lea     VB_AREA+VI_Z(%r14), %rdi
    lea     VB_WORK(%r14), %rdx
    movq    $393216, (%rdx)               /* scratch size */
    call    crypto_kzg_evaluate
    C2      crypto_kzg_validate_g1, %r13, 0, %r14, VB_AREA+VI_P
    test    %rax, %rax
    jnz     6f
    lea     CRYPTO_KZG_SETTINGS_G2_MONOMIAL+BLS_G2(%rbx), %rdi
    lea     VB_AREA(%r14), %rsi
    mov     %r15, %rdx
    call    crypto_kzg_verify_impl
    mov     $CRYPTO_OK, %eax
9:  LEAVE   8
8:  mov     $CRYPTO_BUFFER_TOO_SMALL, %eax
    LEAVE   8
5:  mov     $CRYPTO_KZG_INVALID_COMMITMENT, %eax
    LEAVE   8
6:  mov     $CRYPTO_KZG_INVALID_PROOF, %eax
    LEAVE   8
END_FUNCTION crypto_kzg_verify_blob_kzg_proof

/*
 * crypto_kzg_verify_blob_kzg_proof_batch(settings, blobs, commitments, proofs,
 * scratch, valid) -> status: verifyBlobKzgProofBatch, then verifyKzgProofBatch.
 * work: the polynomial, the work of the evaluation and the challenges, the
 * fixed points, then the arrays of the n entries and the work of the sums.
 */
.set VBB_EVAL, 131072
.set VBB_R, 524288
.set VBB_K, 524320
.set VBB_L1, 524352
.set VBB_L2, 524496
.set VBB_L3, 524640
.set VBB_TMP, 524784
.set VBB_PAIRS, 524928
.set VBB_PW, 525800
.set VBB_ARR, 532480
/* stack: the arrays, the counter and the list addresses */
.set VBS_CG, 0
.set VBS_PG, 8
.set VBS_ZS, 16
.set VBS_YS, 24
.set VBS_RP, 32
.set VBS_ZR, 40
.set VBS_CM, 48
.set VBS_DATA, 56
.set VBS_MSM, 64
.set VBS_PROOFS, 72
.set VBS_I, 80
.set VBS_P, 88
.set VBS_SIZE, 104
FUNCTION crypto_kzg_verify_blob_kzg_proof_batch
    ENTER   VBS_SIZE
    mov     %rdi, %rbx                      /* settings */
    mov     %r8, %r14                       /* scratch, then work */
    mov     %r9, %r15                       /* valid */
    mov     CRYPTO_KZG_LIST_COUNT(%rsi), %r13       /* n */
    KZG_SCRATCH_CHECK %r14, %r13, 8f
    cmp     %r13, CRYPTO_KZG_LIST_COUNT(%rdx)
    jne     4f
    cmp     %r13, CRYPTO_KZG_LIST_COUNT(%rcx)
    jne     4f
    mov     CRYPTO_KZG_LIST_OFFSET(%rsi), %rbp      /* the blobs, commitments and proofs */
    add     %rsi, %rbp
    mov     CRYPTO_KZG_LIST_OFFSET(%rdx), %r12
    add     %rdx, %r12
    mov     CRYPTO_KZG_LIST_OFFSET(%rcx), %rax
    add     %rcx, %rax
    mov     %rax, VBS_PROOFS(%rsp)
    add     $8, %r14
    lea     VBB_ARR(%r14), %rax             /* the arrays */
    imul    $BLS_G1, %r13, %rcx             /* 144 n */
    mov     %r13, %rdx
    shl     $5, %rdx                        /* 32 n */
    mov     %rax, VBS_CG(%rsp)
    add     %rcx, %rax
    mov     %rax, VBS_PG(%rsp)
    add     %rcx, %rax
    mov     %rax, VBS_ZS(%rsp)
    add     %rdx, %rax
    mov     %rax, VBS_YS(%rsp)
    add     %rdx, %rax
    mov     %rax, VBS_RP(%rsp)
    add     %rdx, %rax
    mov     %rax, VBS_ZR(%rsp)
    add     %rdx, %rax
    mov     %rax, VBS_CM(%rsp)
    add     %rcx, %rax
    mov     %rax, VBS_DATA(%rsp)
    imul    $160, %r13, %rcx                /* the data: 24 + 32 + 160 n, then the digest */
    lea     24+32+32(%rax,%rcx), %rax
    mov     %rax, VBS_MSM(%rsp)
    movq    $0, VBS_I(%rsp)
1:  mov     VBS_I(%rsp), %rax            /* each triple: commitment, blob, proof */
    cmp     %r13, %rax
    jae     2f
    imul    $48, %rax, %rdi
    add     %r12, %rdi
    imul    $BLS_G1, %rax, %rsi
    add     VBS_CG(%rsp), %rsi
    call    crypto_kzg_validate_g1
    test    %rax, %rax
    jnz     5f
    mov     %r14, %rdx
    mov     VBS_I(%rsp), %rdi
    shl     $17, %rdi
    add     %rbp, %rdi
    lea     973f(%rip), %rsi
    call    crypto_kzg_blob_to_poly
    test    %eax, %eax
    jnz     9f
    mov     VBS_I(%rsp), %rax            /* z_i = the challenge */
    mov     %rax, %rcx
    shl     $5, %rcx
    add     VBS_ZS(%rsp), %rcx
    mov     %rax, %rdi
    shl     $17, %rdi
    add     %rbp, %rdi
    imul    $48, %rax, %rsi
    add     %r12, %rsi
    lea     VBB_EVAL(%r14), %rdx
    movq    $CRYPTO_KZG_CHALLENGE_SCRATCH, (%rdx)
    call    crypto_kzg_challenge
    mov     VBS_I(%rsp), %rax            /* y_i = p_i(z_i) */
    shl     $5, %rax
    mov     %rax, %rcx
    add     VBS_YS(%rsp), %rcx
    mov     %r14, %rsi
    mov     %rax, %rdi
    add     VBS_ZS(%rsp), %rdi
    lea     VBB_EVAL(%r14), %rdx
    movq    $393216, (%rdx)               /* scratch size */
    call    crypto_kzg_evaluate
    mov     VBS_I(%rsp), %rax
    imul    $48, %rax, %rdi
    add     VBS_PROOFS(%rsp), %rdi
    imul    $BLS_G1, %rax, %rsi
    add     VBS_PG(%rsp), %rsi
    call    crypto_kzg_validate_g1
    test    %rax, %rax
    jnz     6f
    addq    $1, VBS_I(%rsp)
    jmp     1b
2:  mov     VBS_DATA(%rsp), %rdi         /* r: computeVerifyKzgProofBatchChallenge */
    imul    $160, %r13, %rax
    lea     32(%rax), %rcx                  /* count */
    lea     24+32+32(%rax), %rax            /* size */
    mov     %rax, (%rdi)
    movq    $24, 8(%rdi)
    mov     %rcx, 16(%rdi)
    mov     946f(%rip), %rax
    mov     %rax, 24(%rdi)
    mov     946f+8(%rip), %rax
    mov     %rax, 32(%rdi)
    movabs  $0x0010000000000000, %rax       /* I2OSP(4096, 8) */
    mov     %rax, 40(%rdi)
    mov     %r13, %rax                      /* I2OSP(n, 8) */
    bswap   %rax
    mov     %rax, 48(%rdi)
    lea     56(%rdi), %rax
    mov     %rax, VBS_P(%rsp)            /* the next byte of the data */
    movq    $0, VBS_I(%rsp)                      /* i */
3:  mov     VBS_I(%rsp), %rax
    cmp     %r13, %rax
    jae     30f
    imul    $48, %rax, %rsi                 /* commitment, z, y, proof */
    add     %r12, %rsi
    mov     VBS_P(%rsp), %rdi
    mov     $48, %ecx
    rep movsb
    mov     VBS_I(%rsp), %rdi
    shl     $5, %rdi
    add     VBS_ZS(%rsp), %rdi
    mov     VBS_P(%rsp), %rsi
    add     $48, %rsi
    call    crypto_kzg_fr_to_bytes
    mov     VBS_I(%rsp), %rdi
    shl     $5, %rdi
    add     VBS_YS(%rsp), %rdi
    mov     VBS_P(%rsp), %rsi
    add     $80, %rsi
    call    crypto_kzg_fr_to_bytes
    mov     VBS_I(%rsp), %rax
    imul    $48, %rax, %rsi
    add     VBS_PROOFS(%rsp), %rsi
    mov     VBS_P(%rsp), %rdi
    add     $112, %rdi
    mov     $48, %ecx
    rep movsb
    addq    $160, VBS_P(%rsp)
    addq    $1, VBS_I(%rsp)
    jmp     3b
30: mov     VBS_DATA(%rsp), %rdi
    mov     VBS_P(%rsp), %rsi            /* the digest, after the data */
    CALL_GLOBAL crypto_sha256
    lea     VBB_R(%r14), %rsi
    mov     VBS_P(%rsp), %rdi
    call    crypto_kzg_fr_from_digest
    test    %r13, %r13                      /* r^i: computePowers */
    jz      32f
    mov     VBS_RP(%rsp), %rsi
    SET_FR_ONE %rsi, 0
    movq    $1, VBS_I(%rsp)
31: mov     VBS_I(%rsp), %rax
    cmp     %r13, %rax
    jae     32f
    shl     $5, %rax
    mov     VBS_RP(%rsp), %rdx
    add     %rax, %rdx
    lea     -32(%rdx), %rdi
    lea     VBB_R(%r14), %rsi
    call    crypto_kzg_fr_mul
    addq    $1, VBS_I(%rsp)
    jmp     31b
32: lea     VBB_L1(%r14), %rdi              /* the sum of r^i proof_i */
    mov     VBS_PG(%rsp), %rsi
    mov     VBS_RP(%rsp), %rdx
    mov     %r13, %rcx
    mov     VBS_MSM(%rsp), %r8
    call    crypto_kzg_g1_lincomb
    movq    $0, VBS_I(%rsp)                      /* z_i r^i */
33: mov     VBS_I(%rsp), %rax
    cmp     %r13, %rax
    jae     34f
    shl     $5, %rax
    mov     VBS_ZR(%rsp), %rdx
    add     %rax, %rdx
    mov     VBS_ZS(%rsp), %rdi
    add     %rax, %rdi
    mov     VBS_RP(%rsp), %rsi
    add     %rax, %rsi
    call    crypto_kzg_fr_mul
    addq    $1, VBS_I(%rsp)
    jmp     33b
34: lea     VBB_L2(%r14), %rdi              /* the sum of z_i r^i proof_i */
    mov     VBS_PG(%rsp), %rsi
    mov     VBS_ZR(%rsp), %rdx
    mov     %r13, %rcx
    mov     VBS_MSM(%rsp), %r8
    call    crypto_kzg_g1_lincomb
    movq    $0, VBS_I(%rsp)                      /* C_i - [y_i] */
35: mov     VBS_I(%rsp), %rax
    cmp     %r13, %rax
    jae     36f
    shl     $5, %rax
    mov     VBS_YS(%rsp), %rdi
    add     %rax, %rdi
    lea     VBB_TMP(%r14), %rsi
    call    crypto_kzg_fr_neg
    C2      crypto_kzg_fr_canonical, %r14, VBB_TMP, %r14, VBB_K
    G1_GEN  %r14, VBB_TMP
    C3      crypto_bls_g1_mul, %r14, VBB_TMP, %r14, VBB_K, %r14, VBB_PAIRS
    mov     VBS_I(%rsp), %rax
    imul    $BLS_G1, %rax, %rax
    mov     VBS_CG(%rsp), %rdi
    add     %rax, %rdi
    lea     VBB_PAIRS(%r14), %rsi
    mov     VBS_CM(%rsp), %rdx
    add     %rax, %rdx
    CALL_GLOBAL crypto_bls_g1_add
    addq    $1, VBS_I(%rsp)
    jmp     35b
36: lea     VBB_L3(%r14), %rdi              /* the sum of r^i (C_i - [y_i]) */
    mov     VBS_CM(%rsp), %rsi
    mov     VBS_RP(%rsp), %rdx
    mov     %r13, %rcx
    mov     VBS_MSM(%rsp), %r8
    call    crypto_kzg_g1_lincomb
    lea     VBB_PAIRS(%r14), %r12           /* the pairs */
    movq    $2, (%r12)
    COPY    %r12, 8, %r14, VBB_L1, BLS_G1
    lea     152(%r12), %rsi                 /* -[s] */
    lea     CRYPTO_KZG_SETTINGS_G2_MONOMIAL+BLS_G2(%rbx), %rdi
    call    crypto_bls_g2_neg
    lea     VBB_L3(%r14), %rdi
    lea     VBB_L2(%r14), %rsi
    lea     440(%r12), %rdx
    CALL_GLOBAL crypto_bls_g1_add
    G2_GEN  %r12, 584
    mov     %r12, %rdi
    lea     VBB_PW(%r14), %rsi
    mov     %r15, %rdx
    call    crypto_bls_pairing_check
    mov     $CRYPTO_OK, %eax
9:  LEAVE   VBS_SIZE
8:  mov     $CRYPTO_BUFFER_TOO_SMALL, %eax
    LEAVE   VBS_SIZE
4:  mov     $CRYPTO_KZG_LENGTH_MISMATCH, %eax
    LEAVE   VBS_SIZE
5:  mov     $CRYPTO_KZG_INVALID_COMMITMENT, %eax
    LEAVE   VBS_SIZE
6:  mov     $CRYPTO_KZG_INVALID_PROOF, %eax
    LEAVE   VBS_SIZE
END_FUNCTION crypto_kzg_verify_blob_kzg_proof_batch

/* ---------------------------------------------------------------- Cells (Cells.lean, Fft.lean) */

/*
 * crypto_kzg_g1_fft(vals, n, roots, work): the FFT in G1 of the n points at
 * vals, in place (fftG1): the butterflies of fftG1Vector, in the order of
 * fftFieldIter: the bit-reversal permutation, then for each pair the
 * product t of the second point by its root, and the pair (l + t, l - t).
 * n (a power of two) in rsi; roots holds the n-th roots of unity. work holds
 * 320 bytes.
 */
.set GF_T, 0
.set GF_N, 144
.set GF_K, 288
.set GT_J, 0
.set GT_I1, 8
.set GT_I2, 16
.set GT_SIZE, 24
LOCAL_FUNCTION crypto_kzg_g1_fft
    ENTER   (GT_SIZE + 16)
    mov     %rdi, %rbx
    mov     %rsi, %rbp
    mov     %rdx, %r12
    mov     %rcx, %r13
    mov     %rsi, GT_SIZE(%rsp)
    lea     GT_SIZE(%rsp), %rsi
    lea     986f(%rip), %rdx
    call      crypto_kzg_bit_reversal
    xor     %r14d, %r14d                    /* log2 h */
    mov     %rbp, %r15                      /* m */
    shr     $1, %r15
1:  test    %r15, %r15
    jz      9f
    movq    $0, GT_J(%rsp)                  /* pair j < n / 2 */
2:  mov     GT_J(%rsp), %rax
    mov     %r14, %rcx
    mov     %rax, %r9
    shr     %cl, %r9
    mov     $1, %r8d
    shl     %cl, %r8                        /* h */
    lea     -1(%r8), %r10
    and     %rax, %r10                      /* r = j mod h */
    add     $1, %ecx
    shl     %cl, %r9
    add     %r10, %r9                       /* i1 */
    lea     (%r9,%r8), %r11                 /* i2 = i1 + h */
    imul    $BLS_G1, %r9, %r9
    add     %rbx, %r9
    mov     %r9, GT_I1(%rsp)
    imul    $BLS_G1, %r11, %r11
    add     %rbx, %r11
    mov     %r11, GT_I2(%rsp)
    mov     %r15, %rdi                      /* root m r */
    imul    %r10, %rdi
    shl     $5, %rdi
    add     %r12, %rdi
    lea     GF_K(%r13), %rsi
    call    crypto_kzg_fr_canonical
    mov     GT_I2(%rsp), %rdi
    lea     GF_K(%r13), %rsi
    lea     GF_T(%r13), %rdx
    call    crypto_bls_g1_mul
    G2      crypto_bls_g1_neg, %r13, GF_T, %r13, GF_N
    mov     GT_I1(%rsp), %rdi               /* l - t */
    lea     GF_N(%r13), %rsi
    mov     GT_I2(%rsp), %rdx
    CALL_GLOBAL crypto_bls_g1_add
    mov     GT_I1(%rsp), %rdi               /* l + t */
    lea     GF_T(%r13), %rsi
    mov     %rdi, %rdx
    CALL_GLOBAL crypto_bls_g1_add
    mov     GT_J(%rsp), %rax
    add     $1, %rax
    mov     %rax, GT_J(%rsp)
    mov     %rbp, %rcx
    shr     $1, %rcx
    cmp     %rcx, %rax
    jb      2b
    add     $1, %r14
    shr     $1, %r15
    jmp     1b
9:  LEAVE   (GT_SIZE + 16)
END_FUNCTION crypto_kzg_g1_fft

/*
 * crypto_kzg_fk20(settings, coeff, work, cells, proofs): the cells and the
 * proofs of the 4096 coefficients at coeff
 * (computeCellsAndKzgProofsPolynomialcoeff): H_d = the sum of
 * coeff[i + 64 d] [s^i] for d = 1 to 63, then the FFT in G1 of the H_d,
 * padded to 128 with the point at infinity, in bit-reversed order. work
 * holds 720896 bytes; coeff is not in work.
 */
.set FK_EXT, 0
.set FK_H, 524288
.set FK_R, 542720
.set FK_FW, 546816
.set FK_MSM, 548864
LOCAL_FUNCTION crypto_kzg_fk20
    ENTER   8
    mov     %rdi, %rbx
    mov     %rsi, %rbp
    mov     %rdx, %r12
    mov     %rcx, %r13
    mov     %r8, %r14
    mov     %r13, %rdi                      /* the cells */
    mov     %rbp, %rsi
    lea     FK_EXT(%r12), %rdx
    call    crypto_kzg_extended_cells
    mov     $1, %r15d                       /* d */
1:  lea     -1(%r15), %rdi                  /* H_d, in entry d - 1 */
    imul    $BLS_G1, %rdi, %rdi
    lea     FK_H(%r12,%rdi), %rdi
    lea     CRYPTO_KZG_SETTINGS_G1_MONOMIAL(%rbx), %rsi
    mov     %r15, %rdx                      /* coeff[64 d] */
    shl     $11, %rdx
    add     %rbp, %rdx
    mov     %r15, %rcx                      /* 4096 - 64 d points */
    shl     $6, %rcx
    neg     %rcx
    add     $4096, %rcx
    lea     FK_MSM(%r12), %r8
    call    crypto_kzg_g1_lincomb
    add     $1, %r15
    cmp     $64, %r15
    jb      1b
    mov     $63, %r15d                      /* padding */
2:  imul    $BLS_G1, %r15, %rsi
    lea     FK_H(%r12,%rsi), %rsi
    G1_ZERO %rsi, 0
    add     $1, %r15
    cmp     $128, %r15
    jb      2b
    lea     FK_R(%r12), %rdi
    mov     %rdi, %rsi
    lea     972f(%rip), %rdi
    call    crypto_kzg_roots_of_unity
    lea     FK_H(%r12), %rdi
    mov     $128, %esi
    lea     FK_R(%r12), %rdx
    lea     FK_FW(%r12), %rcx
    call    crypto_kzg_g1_fft
    lea     FK_H(%r12), %rdi
    lea     982f(%rip), %rsi
    lea     986f(%rip), %rdx
    call    crypto_kzg_bit_reversal
    xor     %r15d, %r15d
3:  imul    $BLS_G1, %r15, %rdi
    lea     FK_H(%r12,%rdi), %rdi
    imul    $48, %r15, %rsi
    add     %r14, %rsi
    CALL_GLOBAL crypto_bls_g1_compress
    add     $1, %r15
    cmp     $128, %r15
    jb      3b
    LEAVE   8
END_FUNCTION crypto_kzg_fk20

/* crypto_kzg_compute_cells_and_kzg_proofs(settings, blob, scratch, cells, proofs) -> status: computeCellsAndKzgProofs. */
FUNCTION crypto_kzg_compute_cells_and_kzg_proofs
    ENTER   8
    mov     %rdi, %rbx
    mov     %rsi, %rbp
    mov     %rdx, %r12
    mov     %rcx, %r13
    mov     %r8, %r14
    KZG_SCRATCH_CHECK %r12, $0, 8f
    lea     8(%r12), %r15                   /* the polynomial, then the roots, then the work of crypto_kzg_fk20 */
    mov     %r15, %rdx
    mov     %rbp, %rdi
    lea     973f(%rip), %rsi
    call    crypto_kzg_blob_to_poly
    test    %eax, %eax
    jnz     9f
    mov     %r15, %rdi
    lea     131072(%r15), %rsi
    call    crypto_kzg_eval_to_coeff
    mov     %rbx, %rdi
    mov     %r15, %rsi
    lea     262144(%r15), %rdx
    mov     %r13, %rcx
    mov     %r14, %r8
    call    crypto_kzg_fk20
    mov     $CRYPTO_OK, %eax
9:  LEAVE   8
8:  mov     $CRYPTO_BUFFER_TOO_SMALL, %eax
    LEAVE   8
END_FUNCTION crypto_kzg_compute_cells_and_kzg_proofs

/*
 * crypto_kzg_cell_challenge(request, scratch, result) -> status: computeVerifyCellKzgProofBatchChallenge:
 * SHA-256 of "RCKZGCBATCH__V1_" || I2OSP(4096, 8) || I2OSP(64, 8) ||
 * I2OSP(m, 8) || I2OSP(n, 8) || the m commitments || for each cell k:
 * I2OSP(commitment index, 8) || I2OSP(cell index, 8) || its 64 values ||
 * proof k, as a number mod r. request holds m, the address of an array of
 * m commitment addresses, n, then the addresses of the n commitment
 * indices, cell indices (u64 each), cells and proofs. The cells hold
 * canonical values, so their bytes are those of blsFieldToBytes. scratch holds
 * its 8-byte capacity and 104 + 48 m + 2112 n bytes of workspace.
 */
.set CQ_M, 0
.set CQ_COMMITMENTS, 8
.set CQ_N, 16
.set CQ_CIDX, 24
.set CQ_IDX, 32
.set CQ_CELLS, 40
.set CQ_PROOFS, 48
LOCAL_FUNCTION crypto_kzg_cell_challenge
    mov     CQ_M(%rdi), %rax
    imul    $48, %rax, %rax
    mov     CQ_N(%rdi), %rcx
    imul    $2112, %rcx, %rcx
    add     %rcx, %rax
    add     $112, %rax
    mov     (%rsi), %rcx
    cmp     %rax, %rcx
    mov     %rdi, %rax
    mov     %rdx, %rdi
    lea     8(%rsi), %rdx
    mov     %rax, %rsi
    jae     7f
    mov     $CRYPTO_BUFFER_TOO_SMALL, %eax
    ret
    .p2align 4
7:
    ENTER   8
    mov     %rdi, %rbx
    mov     %rsi, %rbp
    mov     %rdx, %r12
    mov     CQ_M(%rbp), %r13
    mov     CQ_N(%rbp), %r14
    imul    $48, %r13, %rax                 /* count = 48 + 48 m + 2112 n */
    imul    $2112, %r14, %rcx
    lea     48(%rax,%rcx), %rax
    mov     %rax, 16(%r12)
    add     $24, %rax                       /* extent of the SHA input */
    mov     %rax, (%r12)
    movq    $24, 8(%r12)
    mov     947f(%rip), %rax
    mov     %rax, 24(%r12)
    mov     947f+8(%rip), %rax
    mov     %rax, 32(%r12)
    movabs  $0x0010000000000000, %rax       /* I2OSP(4096, 8) */
    mov     %rax, 40(%r12)
    movabs  $0x4000000000000000, %rax       /* I2OSP(64, 8) */
    mov     %rax, 48(%r12)
    mov     %r13, %rax
    bswap   %rax
    mov     %rax, 56(%r12)
    mov     %r14, %rax
    bswap   %rax
    mov     %rax, 64(%r12)
    lea     72(%r12), %rdi
    xor     %r15d, %r15d                    /* the commitments */
1:  cmp     %r13, %r15
    jae     2f
    mov     CQ_COMMITMENTS(%rbp), %rsi
    mov     (%rsi,%r15,8), %rsi
    mov     $48, %ecx
    rep movsb
    add     $1, %r15
    jmp     1b
2:  xor     %r15d, %r15d                    /* the cells */
3:  cmp     %r14, %r15
    jae     5f
    mov     CQ_CIDX(%rbp), %rsi
    mov     (%rsi,%r15,8), %rax
    bswap   %rax
    mov     %rax, (%rdi)
    mov     CQ_IDX(%rbp), %rsi
    mov     (%rsi,%r15,8), %rax
    bswap   %rax
    mov     %rax, 8(%rdi)
    add     $16, %rdi
    mov     %r15, %rsi
    shl     $11, %rsi
    add     CQ_CELLS(%rbp), %rsi
    mov     $2048, %ecx
    rep movsb
    imul    $48, %r15, %rsi
    add     CQ_PROOFS(%rbp), %rsi
    mov     $48, %ecx
    rep movsb
    add     $1, %r15
    jmp     3b
5:  mov     %rdi, %r13                      /* the digest, after the data */
    mov     %r12, %rdi
    mov     %r13, %rsi
    CALL_GLOBAL crypto_sha256
    mov     %rbx, %rsi
    mov     %r13, %rdi
    call    crypto_kzg_fr_from_digest
    LEAVE   8
END_FUNCTION crypto_kzg_cell_challenge

/*
 * crypto_kzg_check_cell_indices(indices, n) -> status: CRYPTO_KZG_CELL_INDEX
 * when one of the n u64 values is 128 or more. Both arguments are pointers.
 */
LOCAL_FUNCTION crypto_kzg_check_cell_indices
    UNWIND_END_PROLOGUE
    mov     (%rsi), %rsi
    test    %rsi, %rsi
    jz      2f
1:  cmpq    $CRYPTO_KZG_CELLS_PER_EXT_BLOB, (%rdi)
    jae     8f
    add     $8, %rdi
    sub     $1, %rsi
    jnz     1b
2:  mov     $CRYPTO_OK, %eax
    ret
8:  mov     $CRYPTO_KZG_CELL_INDEX, %eax
    ret
END_FUNCTION crypto_kzg_check_cell_indices

/*
 * crypto_kzg_compute_verify_cell_kzg_proof_batch_challenge(commitments,
 * commitment_indices, cell_indices, cells, proofs, scratch, challenge) ->
 * status: computeVerifyCellKzgProofBatchChallengeExport. challenge, the
 * seventh argument, is on the stack.
 */
.set VQ_REQ, 0
.set VQ_FR, 64
.set VQ_POINT, 96
.set VQ_EVALS, 240
.set VQ_PTRS, 2288
.set VQS_M, 0
.set VQS_N, 8
.set VQS_I, 16
.set VQS_SIZE, 24
FUNCTION crypto_kzg_compute_verify_cell_kzg_proof_batch_challenge
    ENTER   VQS_SIZE
    mov     %rdi, %rbx                      /* commitments */
    mov     %rsi, %rbp                      /* commitment indices */
    mov     %rdx, %r12                      /* cell indices */
    mov     %rcx, %r13                      /* cells */
    mov     %r8, %r14                       /* proofs */
    mov     %r9, %r15                       /* scratch, then work */
    mov     CRYPTO_KZG_LIST_COUNT(%rbx), %rax       /* m */
    mov     %rax, VQS_M(%rsp)
    mov     CRYPTO_KZG_LIST_COUNT(%rbp), %rcx       /* n */
    mov     %rcx, VQS_N(%rsp)
    add     %rcx, %rax
    KZG_SCRATCH_CHECK %r15, %rax, 8f
    add     $8, %r15
    mov     VQS_N(%rsp), %rax
    cmp     %rax, CRYPTO_KZG_LIST_COUNT(%r12)
    jne     4f
    cmp     %rax, CRYPTO_KZG_LIST_COUNT(%r13)
    jne     4f
    cmp     %rax, CRYPTO_KZG_LIST_COUNT(%r14)
    jne     4f
    .irp r, %rbx, %rbp, %r12, %r13, %r14
    mov     CRYPTO_KZG_LIST_OFFSET(\r), %rax
    add     %rax, \r
    .endr
    mov     VQS_M(%rsp), %rax               /* the request */
    mov     %rax, VQ_REQ+CQ_M(%r15)
    lea     VQ_PTRS(%r15), %rax
    mov     %rax, VQ_REQ+CQ_COMMITMENTS(%r15)
    mov     VQS_N(%rsp), %rax
    mov     %rax, VQ_REQ+CQ_N(%r15)
    mov     %rbp, VQ_REQ+CQ_CIDX(%r15)
    mov     %r12, VQ_REQ+CQ_IDX(%r15)
    mov     %r13, VQ_REQ+CQ_CELLS(%r15)
    mov     %r14, VQ_REQ+CQ_PROOFS(%r15)
    movq    $0, VQS_I(%rsp)                 /* each commitment */
1:  mov     VQS_I(%rsp), %rax
    cmp     VQS_M(%rsp), %rax
    jae     2f
    imul    $48, %rax, %rdi
    add     %rbx, %rdi
    mov     %rdi, VQ_PTRS(%r15,%rax,8)
    lea     VQ_POINT(%r15), %rsi
    call    crypto_kzg_validate_g1
    test    %rax, %rax
    jnz     5f
    addq    $1, VQS_I(%rsp)
    jmp     1b
2:  xor     %eax, %eax                      /* each commitment index */
21: cmp     VQS_N(%rsp), %rax
    jae     22f
    mov     (%rbp,%rax,8), %rcx
    cmp     VQS_M(%rsp), %rcx
    jae     6f
    add     $1, %rax
    jmp     21b
22: mov     %r12, %rdi                      /* the cell indices */
    lea     VQS_N(%rsp), %rsi
    call    crypto_kzg_check_cell_indices
    test    %rax, %rax
    jnz     9f
    movq    $0, VQS_I(%rsp)                 /* each proof */
3:  mov     VQS_I(%rsp), %rax
    cmp     VQS_N(%rsp), %rax
    jae     31f
    imul    $48, %rax, %rdi
    add     %r14, %rdi
    lea     VQ_POINT(%r15), %rsi
    call    crypto_kzg_validate_g1
    test    %rax, %rax
    jnz     7f
    addq    $1, VQS_I(%rsp)
    jmp     3b
31: movq    $0, VQS_I(%rsp)                 /* each cell */
32: mov     VQS_I(%rsp), %rax
    cmp     VQS_N(%rsp), %rax
    jae     33f
    lea     VQ_EVALS(%r15), %rdx
    mov     %rax, %rdi
    shl     $11, %rdi
    add     %r13, %rdi
    lea     971f(%rip), %rsi
    call    crypto_kzg_blob_to_poly
    test    %eax, %eax
    jnz     9f
    addq    $1, VQS_I(%rsp)
    jmp     32b
33: lea     VQ_REQ(%r15), %rdi
    mov     VQS_M(%rsp), %rsi
    lea     VQ_PTRS(%r15,%rsi,8), %rsi
    lea     VQ_FR(%r15), %rdx
    imul    $48, CQ_M(%rdi), %rax
    imul    $2112, CQ_N(%rdi), %rcx
    lea     112(%rax,%rcx), %rax
    mov     %rax, (%rsi)
    call    crypto_kzg_cell_challenge
    test    %rax, %rax
    jne     9f
    mov     VQS_SIZE+56(%rsp), %rsi         /* challenge */
    lea     VQ_FR(%r15), %rdi
    call    crypto_kzg_fr_to_bytes
    mov     $CRYPTO_OK, %eax
9:  LEAVE   VQS_SIZE
8:  mov     $CRYPTO_BUFFER_TOO_SMALL, %eax
    LEAVE   VQS_SIZE
4:  mov     $CRYPTO_KZG_LENGTH_MISMATCH, %eax
    LEAVE   VQS_SIZE
5:  mov     $CRYPTO_KZG_INVALID_COMMITMENT, %eax
    LEAVE   VQS_SIZE
6:  mov     $CRYPTO_KZG_COMMITMENT_INDEX, %eax
    LEAVE   VQS_SIZE
7:  mov     $CRYPTO_KZG_INVALID_PROOF, %eax
    LEAVE   VQS_SIZE
END_FUNCTION crypto_kzg_compute_verify_cell_kzg_proof_batch_challenge


/*
 * crypto_kzg_verify_cell_kzg_proof_batch(settings, commitments, cell_indices,
 * cells, proofs, scratch, valid) -> status: verifyCellKzgProofBatch, then
 * verifyCellKzgProofBatchImpl. valid, the seventh argument, is on the stack.
 */
.set VC_DOMAIN, 0
.set VC_R, 262144
.set VC_K, 262176
.set VC_E, 262208
.set VC_SUM, 262240
.set VC_INTERP, 264288
.set VC_IW, 266336
.set VC_LL, 268416
.set VC_RLC, 268560
.set VC_RLI, 268704
.set VC_RLP, 268848
.set VC_PAIRS, 268992
.set VC_PW, 269864
.set VC_REQ, 274472
.set VC_ARR, 278528
/* stack: the arrays of the n entries, counters */
.set VCS_CPTR, 0
.set VCS_CIDX, 8
.set VCS_CG, 16
.set VCS_PG, 24
.set VCS_EV, 32
.set VCS_RP, 40
.set VCS_WT, 48
.set VCS_SH, 56
.set VCS_WR, 64
.set VCS_DATA, 72
.set VCS_MSM, 80
.set VCS_M, 88
.set VCS_J, 96
.set VCS_K, 104
.set VCS_N, 112
.set VCS_DST, 120
.set VCS_SUM, 128
.set VCS_TMP, 160
.set VCS_SIZE, 200
FUNCTION crypto_kzg_verify_cell_kzg_proof_batch
    ENTER   VCS_SIZE
    mov     %rdi, %rbx                      /* settings */
    mov     %rsi, %rbp                      /* commitments */
    mov     %rdx, %r12                      /* cell indices */
    mov     %rcx, %r13                      /* cells */
    mov     %r8, %r14                       /* proofs */
    mov     %r9, %r15                       /* scratch, then work */
    mov     CRYPTO_KZG_LIST_COUNT(%rbp), %rax       /* n */
    mov     %rax, VCS_N(%rsp)
    KZG_SCRATCH_CHECK %r15, %rax, 8f
    add     $8, %r15
    mov     VCS_N(%rsp), %rax
    cmp     %rax, CRYPTO_KZG_LIST_COUNT(%r13)
    jne     4f
    cmp     %rax, CRYPTO_KZG_LIST_COUNT(%r14)
    jne     4f
    cmp     %rax, CRYPTO_KZG_LIST_COUNT(%r12)
    jne     4f
    .irp r, %rbp, %r12, %r13, %r14
    mov     CRYPTO_KZG_LIST_OFFSET(\r), %rax
    add     %rax, \r
    .endr
    mov     %r12, %rdi
    lea     VCS_N(%rsp), %rsi
    call    crypto_kzg_check_cell_indices
    test    %rax, %rax
    jnz     9f
    lea     VC_ARR(%r15), %rax              /* the arrays */
    mov     VCS_N(%rsp), %rcx
    mov     %rax, VCS_CPTR(%rsp)
    lea     (%rax,%rcx,8), %rax
    mov     %rax, VCS_CIDX(%rsp)
    lea     (%rax,%rcx,8), %rax
    mov     %rax, VCS_CG(%rsp)
    imul    $BLS_G1, %rcx, %rdx             /* 144 n */
    add     %rdx, %rax
    mov     %rax, VCS_PG(%rsp)
    add     %rdx, %rax
    mov     %rax, VCS_EV(%rsp)
    mov     %rcx, %rdx
    shl     $11, %rdx
    add     %rdx, %rax
    mov     %rax, VCS_RP(%rsp)
    mov     %rcx, %rdx
    shl     $5, %rdx                        /* 32 n */
    add     %rdx, %rax
    mov     %rax, VCS_WT(%rsp)
    add     %rdx, %rax
    mov     %rax, VCS_SH(%rsp)
    add     %rdx, %rax
    mov     %rax, VCS_WR(%rsp)
    add     %rdx, %rax
    mov     %rax, VCS_DATA(%rsp)
    imul    $2160, %rcx, %rdx               /* the scratch: 112 + 48 m + 2112 n bytes, m <= n */
    lea     112(%rax,%rdx), %rax
    mov     %rax, VCS_MSM(%rsp)
    movq    $0, VCS_K(%rsp)                 /* each commitment: check, and keep the first of equal ones */
    movq    $0, VCS_M(%rsp)
1:  mov     VCS_K(%rsp), %rax
    cmp     VCS_N(%rsp), %rax
    jae     20f
    imul    $48, %rax, %rdi                 /* commitment k */
    add     %rbp, %rdi
    imul    $BLS_G1, VCS_M(%rsp), %rsi
    add     VCS_CG(%rsp), %rsi
    call    crypto_kzg_validate_g1
    test    %rax, %rax
    jnz     5f
    imul    $48, VCS_K(%rsp), %rdi
    add     %rbp, %rdi
    movq    $0, VCS_J(%rsp)                 /* j: the kept commitment with these bytes */
10: mov     VCS_J(%rsp), %rax
    cmp     VCS_M(%rsp), %rax
    jae     12f
    mov     VCS_CPTR(%rsp), %rsi
    mov     (%rsi,%rax,8), %rsi
    EQUAL   %rsi, 0, %rdi, 0, 48
    je      13f
    addq    $1, VCS_J(%rsp)
    jmp     10b
12: mov     VCS_CPTR(%rsp), %rsi            /* a new one: j = m, m + 1 */
    mov     %rdi, (%rsi,%rax,8)
    add     $1, %rax
    mov     %rax, VCS_M(%rsp)
13: mov     VCS_J(%rsp), %rax
    mov     VCS_K(%rsp), %rcx
    mov     VCS_CIDX(%rsp), %rsi
    mov     %rax, (%rsi,%rcx,8)
    addq    $1, VCS_K(%rsp)
    jmp     1b
20: movq    $0, VCS_K(%rsp)                 /* each cell: cellToCosetEvals */
2:  mov     VCS_K(%rsp), %rax
    cmp     VCS_N(%rsp), %rax
    jae     3f
    shl     $11, %rax
    mov     VCS_EV(%rsp), %rdx
    add     %rax, %rdx
    lea     (%r13,%rax), %rdi
    lea     971f(%rip), %rsi
    call    crypto_kzg_blob_to_poly
    test    %eax, %eax
    jnz     9f
    addq    $1, VCS_K(%rsp)
    jmp     2b
3:  movq    $0, VCS_K(%rsp)                 /* each proof */
30: mov     VCS_K(%rsp), %rax
    cmp     VCS_N(%rsp), %rax
    jae     31f
    imul    $48, %rax, %rdi
    add     %r14, %rdi
    imul    $BLS_G1, %rax, %rsi
    add     VCS_PG(%rsp), %rsi
    call    crypto_kzg_validate_g1
    test    %rax, %rax
    jnz     6f
    addq    $1, VCS_K(%rsp)
    jmp     30b
31: mov     VCS_M(%rsp), %rax               /* r */
    mov     %rax, VC_REQ+CQ_M(%r15)
    mov     VCS_CPTR(%rsp), %rax
    mov     %rax, VC_REQ+CQ_COMMITMENTS(%r15)
    mov     VCS_N(%rsp), %rax
    mov     %rax, VC_REQ+CQ_N(%r15)
    mov     VCS_CIDX(%rsp), %rax
    mov     %rax, VC_REQ+CQ_CIDX(%r15)
    mov     %r12, VC_REQ+CQ_IDX(%r15)
    mov     %r13, VC_REQ+CQ_CELLS(%r15)
    mov     %r14, VC_REQ+CQ_PROOFS(%r15)
    lea     VC_REQ(%r15), %rdi
    mov     VCS_DATA(%rsp), %rsi
    lea     VC_R(%r15), %rdx
    imul    $48, CQ_M(%rdi), %rax
    imul    $2112, CQ_N(%rdi), %rcx
    lea     112(%rax,%rcx), %rax
    mov     %rax, (%rsi)
    call    crypto_kzg_cell_challenge
    test    %rax, %rax
    jne     9f
    cmpq    $0, VCS_N(%rsp)                 /* r^k */
    je      41f
    mov     VCS_RP(%rsp), %rsi
    SET_FR_ONE %rsi, 0
    movq    $1, VCS_K(%rsp)
40: mov     VCS_K(%rsp), %rax
    cmp     VCS_N(%rsp), %rax
    jae     41f
    shl     $5, %rax
    mov     VCS_RP(%rsp), %rdx
    add     %rax, %rdx
    lea     -32(%rdx), %rdi
    lea     VC_R(%r15), %rsi
    call    crypto_kzg_fr_mul
    addq    $1, VCS_K(%rsp)
    jmp     40b
41: lea     VC_LL(%r15), %rdi               /* LL = the sum of r^k proof_k */
    mov     VCS_PG(%rsp), %rsi
    mov     VCS_RP(%rsp), %rdx
    mov     VCS_N(%rsp), %rcx
    mov     VCS_MSM(%rsp), %r8
    call    crypto_kzg_g1_lincomb
    mov     VCS_WT(%rsp), %rdi              /* weights[i] = the sum of r^k over the cells of commitment i */
    mov     VCS_M(%rsp), %rcx
    shl     $5, %rcx
    xor     %eax, %eax
    rep stosb
    movq    $0, VCS_K(%rsp)
44: mov     VCS_K(%rsp), %rax
    cmp     VCS_N(%rsp), %rax
    jae     45f
    mov     VCS_CIDX(%rsp), %rsi
    mov     (%rsi,%rax,8), %rdi
    shl     $5, %rdi
    add     VCS_WT(%rsp), %rdi
    mov     %rdi, VCS_DST(%rsp)
    mov     %rax, %rsi
    shl     $5, %rsi
    add     VCS_RP(%rsp), %rsi
    lea     VCS_SUM(%rsp), %rdx
    call    crypto_kzg_fr_add
    mov     VCS_DST(%rsp), %rdi
    KZG_COPY_16 %rdi, 0, %rsp, VCS_SUM, 32
    addq    $1, VCS_K(%rsp)
    jmp     44b
45: lea     VC_RLC(%r15), %rdi              /* RLC = the sum of weights[i] C_i */
    mov     VCS_CG(%rsp), %rsi
    mov     VCS_WT(%rsp), %rdx
    mov     VCS_M(%rsp), %rcx
    mov     VCS_MSM(%rsp), %r8
    call    crypto_kzg_g1_lincomb
    mov     %r15, %rdi                      /* the domain: rootsOfUnityBrp 8192 */
    mov     %rdi, %rsi
    lea     974f(%rip), %rdi
    call    crypto_kzg_roots_of_unity
    mov     %r15, %rdi
    lea     984f(%rip), %rsi
    lea     985f(%rip), %rdx
    call    crypto_kzg_bit_reversal
    xor     %ecx, %ecx                      /* shift_k = domain[64 cell index] */
46: cmp     VCS_N(%rsp), %rcx
    jae     47f
    mov     (%r12,%rcx,8), %rsi
    shl     $11, %rsi
    add     %r15, %rsi
    mov     %rcx, %rdi
    shl     $5, %rdi
    add     VCS_SH(%rsp), %rdi
    .irp i, 0, 8, 16, 24
    mov     \i(%rsi), %rax
    mov     %rax, \i(%rdi)
    .endr
    add     $1, %rcx
    jmp     46b
47: lea     VC_SUM(%r15), %rdi              /* the sum of r^k I_k */
    mov     $2048, %ecx
    xor     %eax, %eax
    rep stosb
    movq    $0, VCS_K(%rsp)
48: mov     VCS_K(%rsp), %rax
    cmp     VCS_N(%rsp), %rax
    jae     49f
    lea     VC_INTERP(%r15), %rdi
    mov     %rax, %rsi
    shl     $5, %rsi
    add     VCS_SH(%rsp), %rsi
    mov     %rax, %rdx
    shl     $11, %rdx
    add     VCS_EV(%rsp), %rdx
    lea     VC_IW(%r15), %rcx
    call    crypto_kzg_interpolate
    movq    $0, VCS_J(%rsp)                 /* sum += r^k interp */
480: mov    VCS_J(%rsp), %rax
    shl     $5, %rax
    lea     VC_INTERP(%r15,%rax), %rdi
    mov     VCS_K(%rsp), %rsi
    shl     $5, %rsi
    add     VCS_RP(%rsp), %rsi
    lea     VCS_TMP(%rsp), %rdx
    call    crypto_kzg_fr_mul
    mov     VCS_J(%rsp), %rax
    shl     $5, %rax
    lea     VC_SUM(%r15,%rax), %rdi
    mov     %rdi, VCS_DST(%rsp)
    lea     VCS_TMP(%rsp), %rsi
    lea     VCS_SUM(%rsp), %rdx
    call    crypto_kzg_fr_add
    mov     VCS_DST(%rsp), %rdi
    KZG_COPY_16 %rdi, 0, %rsp, VCS_SUM, 32
    mov     VCS_J(%rsp), %rax
    add     $1, %rax
    mov     %rax, VCS_J(%rsp)
    cmp     $64, %rax
    jb      480b
    addq    $1, VCS_K(%rsp)
    jmp     48b
49: lea     VC_RLI(%r15), %rdi              /* RLI = [the sum at s] */
    lea     CRYPTO_KZG_SETTINGS_G1_MONOMIAL(%rbx), %rsi
    lea     VC_SUM(%r15), %rdx
    mov     $64, %ecx
    mov     VCS_MSM(%rsp), %r8
    call    crypto_kzg_g1_lincomb
    movq    $64, VC_E(%r15)                 /* r^k shift_k^64 */
    movq    $0, VC_E+8(%r15)
    movq    $0, VC_E+16(%r15)
    movq    $0, VC_E+24(%r15)
    movq    $0, VCS_K(%rsp)
50: mov     VCS_K(%rsp), %rax
    cmp     VCS_N(%rsp), %rax
    jae     51f
    lea     VC_K(%r15), %rdx
    mov     %rax, %rdi
    shl     $5, %rdi
    add     VCS_SH(%rsp), %rdi
    lea     VC_E(%r15), %rsi
    call    crypto_kzg_fr_pow
    mov     VCS_K(%rsp), %rax
    shl     $5, %rax
    mov     VCS_WR(%rsp), %rdx
    add     %rax, %rdx
    mov     VCS_RP(%rsp), %rdi
    add     %rax, %rdi
    lea     VC_K(%r15), %rsi
    call    crypto_kzg_fr_mul
    addq    $1, VCS_K(%rsp)
    jmp     50b
51: lea     VC_RLP(%r15), %rdi              /* RLP = the sum of r^k shift_k^64 proof_k */
    mov     VCS_PG(%rsp), %rsi
    mov     VCS_WR(%rsp), %rdx
    mov     VCS_N(%rsp), %rcx
    mov     VCS_MSM(%rsp), %r8
    call    crypto_kzg_g1_lincomb
    lea     VC_PAIRS(%r15), %r12            /* the pairs: (LL, [s^64]), (RLC - RLI + RLP, -[1]) */
    movq    $2, (%r12)
    COPY    %r12, 8, %r15, VC_LL, BLS_G1
    KZG_COPY_16 %r12, 152, %rbx, CRYPTO_KZG_SETTINGS_G2_MONOMIAL + 64 * BLS_G2, BLS_G2
    lea     VC_RLI(%r15), %rdi
    mov     %rdi, %rsi
    CALL_GLOBAL crypto_bls_g1_neg
    lea     VC_RLC(%r15), %rdi
    lea     VC_RLI(%r15), %rsi
    lea     440(%r12), %rdx
    CALL_GLOBAL crypto_bls_g1_add
    lea     440(%r12), %rdi
    lea     VC_RLP(%r15), %rsi
    mov     %rdi, %rdx
    CALL_GLOBAL crypto_bls_g1_add
    lea     584(%r12), %rsi
    lea     CRYPTO_KZG_SETTINGS_G2_MONOMIAL(%rbx), %rdi
    call    crypto_bls_g2_neg
    mov     %r12, %rdi
    lea     VC_PW(%r15), %rsi
    mov     VCS_SIZE+56(%rsp), %rdx         /* valid */
    call    crypto_bls_pairing_check
    mov     $CRYPTO_OK, %eax
9:  LEAVE   VCS_SIZE
8:  mov     $CRYPTO_BUFFER_TOO_SMALL, %eax
    jmp     9b
4:  mov     $CRYPTO_KZG_LENGTH_MISMATCH, %eax
    jmp     9b
5:  mov     $CRYPTO_KZG_INVALID_COMMITMENT, %eax
    jmp     9b
6:  mov     $CRYPTO_KZG_INVALID_PROOF, %eax
    jmp     9b
END_FUNCTION crypto_kzg_verify_cell_kzg_proof_batch

/*
 * crypto_kzg_recover_cells_and_kzg_proofs(settings, cell_indices, cells,
 * scratch, recovered_cells, recovered_proofs) -> status:
 * recoverCellsAndKzgProofs: the checks, recoverPolynomialcoeff, then the
 * cells and proofs of crypto_kzg_fk20.
 */
.set RC_EVALS, 0
.set RC_EXT, 262144
.set RC_ROU, 524288
.set RC_ZC, 786432
.set RC_ZE, 1048576
.set RC_ZI, 1310720
.set RC_R128, 1572864
.set RC_SHORT, 1576960
.set RC_MISS, 1581056
.set RC_X, 1582080
.set RC_T, 1582112
.set RCS_N, 0
.set RCS_I, 8
.set RCS_K, 16
.set RCS_NM, 24
.set RCS_SIZE, 40
FUNCTION crypto_kzg_recover_cells_and_kzg_proofs
    ENTER   RCS_SIZE
    mov     %rdi, %rbx                      /* settings */
    mov     %rsi, %rbp                      /* cell indices */
    mov     %rdx, %r12                      /* cells */
    mov     %rcx, %r13                      /* scratch, then work */
    mov     %r8, %r14
    mov     %r9, %r15
    KZG_SCRATCH_CHECK %r13, $0, 8f
    add     $8, %r13
    mov     CRYPTO_KZG_LIST_COUNT(%rbp), %rax       /* n */
    mov     %rax, RCS_N(%rsp)
    cmp     %rax, CRYPTO_KZG_LIST_COUNT(%r12)
    jne     4f
    cmp     $CRYPTO_KZG_CELLS_PER_EXT_BLOB / 2, %rax
    jb      5f
    cmp     $CRYPTO_KZG_CELLS_PER_EXT_BLOB, %rax
    ja      6f
    mov     CRYPTO_KZG_LIST_OFFSET(%rbp), %rax
    add     %rax, %rbp
    mov     CRYPTO_KZG_LIST_OFFSET(%r12), %rax
    add     %rax, %r12
    mov     %rbp, %rdi
    lea     RCS_N(%rsp), %rsi
    call    crypto_kzg_check_cell_indices
    test    %rax, %rax
    jnz     9f
    mov     $1, %ecx                        /* strictly ascending */
1:  cmp     RCS_N(%rsp), %rcx
    jae     2f
    mov     (%rbp,%rcx,8), %rax
    cmp     -8(%rbp,%rcx,8), %rax
    jbe     7f
    add     $1, %rcx
    jmp     1b
2:  movq    $0, RCS_I(%rsp)                 /* cellToCosetEvals */
3:  mov     RCS_I(%rsp), %rax
    cmp     RCS_N(%rsp), %rax
    jae     10f
    shl     $11, %rax
    lea     RC_EVALS(%r13,%rax), %rdx
    lea     (%r12,%rax), %rdi
    lea     971f(%rip), %rsi
    call    crypto_kzg_blob_to_poly
    test    %eax, %eax
    jnz     9f
    addq    $1, RCS_I(%rsp)
    jmp     3b
10: lea     RC_ROU(%r13), %rdi              /* the 8192-th roots of unity */
    mov     %rdi, %rsi
    lea     974f(%rip), %rdi
    call    crypto_kzg_roots_of_unity
    lea     RC_EXT(%r13), %rdi              /* E: the values in their places, zeros elsewhere */
    mov     $262144, %ecx
    xor     %eax, %eax
    rep stosb
    xor     %edx, %edx
12: cmp     RCS_N(%rsp), %rdx
    jae     14f
    mov     (%rbp,%rdx,8), %rdi
    shl     $11, %rdi
    lea     RC_EXT(%r13,%rdi), %rdi
    mov     %rdx, %rsi
    shl     $11, %rsi
    lea     RC_EVALS(%r13,%rsi), %rsi
    mov     $2048, %ecx
    rep movsb
    add     $1, %rdx
    jmp     12b
14: lea     RC_EXT(%r13), %rdi
    lea     984f(%rip), %rsi
    lea     985f(%rip), %rdx
    call    crypto_kzg_bit_reversal
    lea     RC_R128(%r13), %rdi             /* the missing cells, and their roots */
    mov     %rdi, %rsi
    lea     972f(%rip), %rdi
    call    crypto_kzg_roots_of_unity
    xor     %edx, %edx                      /* cell index ci */
    xor     %r8d, %r8d                      /* missing count */
15: xor     %ecx, %ecx
16: cmp     RCS_N(%rsp), %rcx
    jae     17f
    cmp     %rdx, (%rbp,%rcx,8)
    je      18f
    add     $1, %rcx
    jmp     16b
17: mov     %rdx, RC_MISS(%r13,%r8,8)
    add     $1, %r8
18: add     $1, %rdx
    cmp     $128, %rdx
    jb      15b
    mov     %r8, RCS_NM(%rsp)
    lea     RC_SHORT(%r13), %rsi            /* the short polynomial: 1, then times (X - x) for each */
    SET_FR_ONE %rsi, 0
    movq    $0, RCS_I(%rsp)                 /* missing cells done; also the length - 1 */
20: mov     RCS_I(%rsp), %rax
    cmp     RCS_NM(%rsp), %rax
    jae     25f
    mov     RC_MISS(%r13,%rax,8), %rax      /* x = root rev(mci) of 128 */
    xor     %esi, %esi
    mov     $7, %ecx
21: shl     $1, %rsi
    mov     %rax, %rdx
    and     $1, %edx
    or      %rdx, %rsi
    shr     $1, %rax
    sub     $1, %ecx
    jnz     21b
    shl     $5, %rsi
    lea     RC_R128(%r13,%rsi), %rsi
    lea     RC_X(%r13), %r12               /* retain the root copy across field calls */
    .irp i, 0, 8, 16, 24
    mov     \i(%rsi), %rax
    mov     %rax, \i(%r12)
    .endr
    mov     RCS_I(%rsp), %rax               /* p[L] = p[L - 1], L = count + 1 */
    shl     $5, %rax
    lea     RC_SHORT(%r13,%rax), %rsi
    .irp i, 0, 8, 16, 24
    mov     \i(%rsi), %rdx
    mov     %rdx, 32+\i(%rsi)
    .endr
    mov     RCS_I(%rsp), %rax               /* k from L - 1 down to 1: p[k] = p[k - 1] - x p[k] */
    mov     %rax, RCS_K(%rsp)
22: cmpq    $0, RCS_K(%rsp)
    je      23f
    lea     RC_T(%r13), %rdx
    mov     RCS_K(%rsp), %rdi
    shl     $5, %rdi
    lea     RC_SHORT(%r13,%rdi), %rdi
    lea     RC_X(%r13), %rsi
    call    crypto_kzg_fr_mul
    mov     RCS_K(%rsp), %rdi
    shl     $5, %rdi
    lea     RC_SHORT(%r13,%rdi), %rdx
    lea     -32(%rdx), %rdi
    lea     RC_T(%r13), %rsi
    call    crypto_kzg_fr_sub
    subq    $1, RCS_K(%rsp)
    jmp     22b
23: lea     RC_SHORT(%r13), %rdi            /* p[0] = -(x p[0]) */
    mov     %r12, %rsi
    lea     RC_T(%r13), %rdx
    call    crypto_kzg_fr_mul
    lea     RC_T(%r13), %rdi
    lea     RC_SHORT(%r13), %rsi
    call    crypto_kzg_fr_neg
    addq    $1, RCS_I(%rsp)
    jmp     20b
25: lea     RC_ZC(%r13), %rdi               /* Z: coefficient i of the short one at 64 i */
    mov     $262144, %ecx
    xor     %eax, %eax
    rep stosb
    xor     %ecx, %ecx
27: cmp     RCS_I(%rsp), %rcx
    ja      28f
    mov     %rcx, %rsi
    shl     $5, %rsi
    lea     RC_SHORT(%r13,%rsi), %rsi
    mov     %rcx, %rdi
    shl     $11, %rdi
    lea     RC_ZC(%r13,%rdi), %rdi
    .irp i, 0, 8, 16, 24
    mov     \i(%rsi), %rax
    mov     %rax, \i(%rdi)
    .endr
    add     $1, %rcx
    jmp     27b
28: lea     RC_ZE(%r13), %rdi               /* the FFT of Z */
    lea     RC_ZC(%r13), %rsi
    mov     $262144, %ecx
    rep movsb
    lea     RC_ZE(%r13), %rdi
    lea     984f(%rip), %rsi
    lea     RC_ROU(%r13), %rdx
    lea     987b(%rip), %rcx
    call    crypto_kzg_fft
    movq    $0, RCS_I(%rsp)                 /* E Z, then P Z = its inverse FFT */
29: mov     RCS_I(%rsp), %rax
    shl     $5, %rax
    lea     RC_ZE(%r13,%rax), %rdi
    lea     RC_EXT(%r13,%rax), %rsi
    lea     RC_T(%r13), %rdx
    call    crypto_kzg_fr_mul
    mov     RCS_I(%rsp), %rax
    shl     $5, %rax
    lea     RC_EXT(%r13,%rax), %rdi
    KZG_COPY_16 %rdi, 0, %r13, RC_T, 32
    addq    $1, RCS_I(%rsp)
    cmpq    $8192, RCS_I(%rsp)
    jb      29b
    lea     RC_EXT(%r13), %rdi
    lea     984f(%rip), %rsi
    lea     RC_ROU(%r13), %rdx
    mov     %rdx, %rbp                      /* retain the roots pointer across transforms */
    lea     988b(%rip), %rcx
    call    crypto_kzg_fft
    lea     RC_EXT(%r13), %rdi              /* P Z and Z over the coset */
    mov     $8192, %esi
    mov     %rbp, %rdx
    xor     %ecx, %ecx
    call    crypto_kzg_coset_fft
    lea     RC_ZE(%r13), %rdi
    lea     RC_ZC(%r13), %rsi
    mov     $262144, %ecx
    rep movsb
    lea     RC_ZE(%r13), %rdi
    mov     $8192, %esi
    mov     %rbp, %rdx
    xor     %ecx, %ecx
    call    crypto_kzg_coset_fft
    lea     RC_ZI(%r13), %rdx               /* P = P Z / Z over the coset */
    lea     RC_ZE(%r13), %rdi
    lea     974f(%rip), %rsi
    call    crypto_kzg_batch_inverse
    movq    $0, RCS_I(%rsp)
30: mov     RCS_I(%rsp), %rax
    shl     $5, %rax
    lea     RC_EXT(%r13,%rax), %rdi
    lea     RC_ZI(%r13,%rax), %rsi
    lea     RC_T(%r13), %rdx
    call    crypto_kzg_fr_mul
    mov     RCS_I(%rsp), %rax
    shl     $5, %rax
    lea     RC_EXT(%r13,%rax), %rdi
    KZG_COPY_16 %rdi, 0, %r13, RC_T, 32
    addq    $1, RCS_I(%rsp)
    cmpq    $8192, RCS_I(%rsp)
    jb      30b
    lea     RC_EXT(%r13), %rdi
    mov     $8192, %esi
    mov     %rbp, %rdx
    mov     $1, %ecx
    call    crypto_kzg_coset_fft
    mov     %rbx, %rdi                      /* the cells and proofs of the first 4096 coefficients */
    lea     RC_EXT(%r13), %rsi
    mov     %rbp, %rdx
    mov     %r14, %rcx
    mov     %r15, %r8
    call    crypto_kzg_fk20
    mov     $CRYPTO_OK, %eax
9:  LEAVE   RCS_SIZE
8:  mov     $CRYPTO_BUFFER_TOO_SMALL, %eax
    LEAVE   RCS_SIZE
4:  mov     $CRYPTO_KZG_LENGTH_MISMATCH, %eax
    LEAVE   RCS_SIZE
5:  mov     $CRYPTO_KZG_NOT_ENOUGH_CELLS, %eax
    LEAVE   RCS_SIZE
6:  mov     $CRYPTO_KZG_TOO_MANY_CELLS, %eax
    LEAVE   RCS_SIZE
7:  mov     $CRYPTO_KZG_INDICES_NOT_ASCENDING, %eax
    LEAVE   RCS_SIZE
END_FUNCTION crypto_kzg_recover_cells_and_kzg_proofs

/* Preserve the checked displacement to the shared BLS and Fr literals. */
.p2align 3
971:
    .quad 64
972:
    .quad 128
973:
    .quad 4096
974:
    .quad 8192

    .org    crypto_kzg_fr_mul + 0x4d30

/* ---------------------------------------------------------------- Constants */

.macro BLS_FP_MODULUS
    .quad   0xB9FEFFFFFFFFAAAB, 0x1EABFFFEB153FFFF, 0x6730D2A0F6B0F624, 0x64774B84F38512BF, 0x4B1BA7B6434BACD7, 0x1A0111EA397FE69A
.endm

    .p2align 3
/* p, -p^-1 mod 2^64, 2^384 mod p, 2^768 mod p (Fp.lean) */
900:
    BLS_FP_MODULUS
    .quad   0x89F3FFFCFFFCFFFD
    .quad   0x760900000002FFFD, 0xEBF4000BC40C0002, 0x5F48985753C758BA, 0x77CE585370525745, 0x5C071A97A256EC6D, 0x15F65EC3FA80E493
    .quad   0xF4DF1F341C341746, 0x0A76E6A609D104F1, 0x8DE5476C4C95B6D5, 0x67EB88A9939D83C0, 0x9A793E85B519952D, 0x11988FE592CAE3AA
/* b' = 4 (1 + u) of E2, Montgomery form */
901:
    .quad   0xAA270000000CFFF3, 0x53CC0032FC34000A, 0x478FE97A6B0A807F, 0xB1D37EBEE6BA24D7, 0x8EC9733BBF78AB2F, 0x09D645513D83DE7E
    .quad   0xAA270000000CFFF3, 0x53CC0032FC34000A, 0x478FE97A6B0A807F, 0xB1D37EBEE6BA24D7, 0x8EC9733BBF78AB2F, 0x09D645513D83DE7E
/* 1 / 2, Montgomery form (Fp2.sqrt: BaseField.inverse 2) */
903:
    .quad   0x1804000000015554, 0x855000053AB00001, 0x633CB57C253C276F, 0x6E22D1EC31EBB502, 0xD3916126F2D14CA2, 0x17FBB8571A006596
/* the generator of G2, x.c0, x.c1, y.c0, y.c1, Montgomery form (G2.lean) */
905:
    .quad   0xF5F28FA202940A10, 0xB3F5FB2687B4961A, 0xA1A893B53E2AE580, 0x9894999D1A3CAEE9, 0x6F67B7631863366B, 0x058191924350BCD7
    .quad   0xA5A9C0759E23F606, 0xAAA0C59DBCCD60C3, 0x3BB17E18E2867806, 0x1B1AB6CC8541B367, 0xC2B6ED0EF2158547, 0x11922A097360EDF3
    .quad   0x4C730AF860494C4A, 0x597CFA1F5E369C5A, 0xE7E6856CAA0A635A, 0xBBEFB5E96E0D495F, 0x07D3A975F0EF25A2, 0x0083FD8E7E80DAE5
    .quad   0xADC0FC92DF64B05D, 0x18AA270A2B1461DC, 0x86ADAC6A3BE4EBA0, 0x79495C4EC93DA33A, 0xE7175850A43CCAED, 0x0B2BC2A163DE1BF2
/* the generator of G1, x then y, Montgomery form (G1.lean) */
904:
    .quad   0x5CB38790FD530C16, 0x7817FC679976FFF5, 0x154F95C7143BA1C1, 0xF0AE6ACDF3D0E747, 0xEDCE6ECC21DBF440, 0x120177419E0BFB75
    .quad   0xBAAC93D50CE72271, 0x8C22631A7918FD8E, 0xDD595F13570725CE, 0x51AC582950405194, 0x0E1C8C3FAD0059C0, 0x0BBC3EFC5008A26A
/* p - 2, the exponent of Fp.inverse */
917:
    .quad   0xB9FEFFFFFFFFAAA9, 0x1EABFFFEB153FFFF, 0x6730D2A0F6B0F624, 0x64774B84F38512BF, 0x4B1BA7B6434BACD7, 0x1A0111EA397FE69A
/* (p + 1) / 4, the exponent of Fp.sqrt */
918:
    .quad   0xEE7FBFFFFFFFEAAB, 0x07AAFFFFAC54FFFF, 0xD9CC34A83DAC3D89, 0xD91DD2E13CE144AF, 0x92C6E9ED90D2EB35, 0x0680447A8E5FF9A6
/* b = 4 of E1, Montgomery form */
923:
    .quad   0xAA270000000CFFF3, 0x53CC0032FC34000A, 0x478FE97A6B0A807F, 0xB1D37EBEE6BA24D7, 0x8EC9733BBF78AB2F, 0x09D645513D83DE7E
/* r, the order of G1 and G2 (Fr.lean), 4 limbs */
924:
    .quad   0xFFFFFFFF00000001, 0x53BDA402FFFE5BFE, 0x3339D80809A1D805, 0x73EDA753299D7D48
/* beta, the cube root of 1 in Fp with sigma = -x^2 on G1 (crypto_bls_g1_in_subgroup), Montgomery form */
928:
    .quad   0x30F1361B798A64E8, 0xF3B8DDAB7ECE5A2A, 0x16A8CA3AC61577F7, 0xC26A2FF874FD029B, 0x3636B76660701C6E, 0x051BA4AB241B6160
/* the psi constants of HashToCurve.lean: c1Psi = 1 / (1 + u)^((p - 1) / 3), then c2Psi = 1 / (1 + u)^((p - 1) / 2), Montgomery form */
907:
    .quad   0x0000000000000000, 0x0000000000000000, 0x0000000000000000, 0x0000000000000000, 0x0000000000000000, 0x0000000000000000
    .quad   0x890DC9E4867545C3, 0x2AF322533285A5D5, 0x50880866309B7E2C, 0xA20D1B8C7E881024, 0x14E4F04FE2DB9068, 0x14E56D3F1564853A
    .quad   0x3E2F585DA55C9AD1, 0x4294213D86C18183, 0x382844C88B623732, 0x92AD2AFD19103E18, 0x1D794E4FAC7CF0B9, 0x0BD592FC7D825EC8
    .quad   0x7BCFA7A25AA30FDA, 0xDC17DEC12A927E7C, 0x2F088DD86B4EBEF1, 0xD1CA2087DA74D4A7, 0x2DA2596696CEBC1D, 0x0E2B7EEDBBFD87D2
/* c1Psi2 = 1 / 2^((p - 1) / 3), in Fp, Montgomery form */
908:
    .quad   0xCD03C9E48671F071, 0x5DAB22461FCDA5D2, 0x587042AFD3851B95, 0x8EB60EBE01BACB9E, 0x03F97D6E83D050D2, 0x18F0206554638741
/* the SSWU constants of HashToCurve.lean: A' = 240 u, B' = 1012 (1 + u), Z = -(2 + u), Montgomery form */
910:
    .quad   0x0000000000000000, 0x0000000000000000, 0x0000000000000000, 0x0000000000000000, 0x0000000000000000, 0x0000000000000000
    .quad   0xE53A000003135242, 0x01080C0FDEF80285, 0xE7889EDBE340F6BD, 0x0B51375126310601, 0x02D6985717C744AB, 0x1220B4E979EA5467
    .quad   0x22EA00000CF89DB2, 0x6EC832DF71380AA4, 0x6E1B94403DB5A66E, 0x75BF3C53A79473BA, 0x3DD3A569412C0A34, 0x125CDB5E74DC4FD1
    .quad   0x22EA00000CF89DB2, 0x6EC832DF71380AA4, 0x6E1B94403DB5A66E, 0x75BF3C53A79473BA, 0x3DD3A569412C0A34, 0x125CDB5E74DC4FD1
    .quad   0x87EBFFFFFFF9555C, 0x656FFFE5DA8FFFFA, 0x0FD0749345D33AD2, 0xD951E663066576F4, 0xDE291A3D41E980D3, 0x0815664C7DFE040D
    .quad   0x43F5FFFFFFFCAAAE, 0x32B7FFF2ED47FFFD, 0x07E83A49A2E99D69, 0xECA8F3318332BB7A, 0xEF148D1EA0F4C069, 0x040AB3263EFF0206
/* the 3-isogeny of HashToCurve.lean: k10..k13, k20, k21, k30..k33, k40, one, k42, each c0 then c1, Montgomery form */
913:
/* k10 */
    .quad   0x47F671C71CE05E62, 0x06DD57071206393E, 0x7C80CD2AF3FD71A2, 0x048103EA9E6CD062, 0xC54516ACC8D037F6, 0x13808F550920EA41
    .quad   0x47F671C71CE05E62, 0x06DD57071206393E, 0x7C80CD2AF3FD71A2, 0x048103EA9E6CD062, 0xC54516ACC8D037F6, 0x13808F550920EA41
/* k11 */
    .quad   0x0000000000000000, 0x0000000000000000, 0x0000000000000000, 0x0000000000000000, 0x0000000000000000, 0x0000000000000000
    .quad   0x5FE55555554C71D0, 0x873FFFDD236AAAA3, 0x6A6B4619B26EF918, 0x21C2888408874945, 0x2836CDA7028CABC5, 0x0AC73310A7FD5ABD
/* k12 */
    .quad   0x0A0C5555555971C3, 0xDB0C00101F9EAAAE, 0xB1FB2F941D797997, 0xD3960742EF416E1C, 0xB70040E2C20556F4, 0x149D7861E581393B
    .quad   0xAFF2AAAAAAA638E8, 0x439FFFEE91B55551, 0xB535A30CD9377C8C, 0x90E144420443A4A2, 0x941B66D3814655E2, 0x0563998853FEAD5E
/* k13 */
    .quad   0x40AAC71C71C725ED, 0x190955557A84E38E, 0xD817050A8F41ABC3, 0xD86485D4C87F6FB1, 0x696EB479F885D059, 0x198E1A74328002D2
    .quad   0x0000000000000000, 0x0000000000000000, 0x0000000000000000, 0x0000000000000000, 0x0000000000000000, 0x0000000000000000
/* k20 */
    .quad   0x0000000000000000, 0x0000000000000000, 0x0000000000000000, 0x0000000000000000, 0x0000000000000000, 0x0000000000000000
    .quad   0x1F3AFFFFFF13AB97, 0xF25BFC611DA3FF3E, 0xCA3757CB3819B208, 0x3E6427366F8CEC18, 0x03977BC86095B089, 0x04F69DB13F39A952
/* k21 */
    .quad   0x447600000027552E, 0xDCB8009A43480020, 0x6F7EE9CE4A6E8B59, 0xB10330B7C0A95BC6, 0x6140B1FCFB1E54B7, 0x0381BE097F0BB4E1
    .quad   0x7588FFFFFFD8557D, 0x41F3FF646E0BFFDF, 0xF7B1E8D2AC426ACA, 0xB3741ACD32DBB6F8, 0xE9DAF5B9482D581F, 0x167F53E0BA7431B8
/* k30 */
    .quad   0x96D8F684BDFC77BE, 0xB530E4F43B66D0E2, 0x184A88FF379652FD, 0x57CB23ECFAE804E1, 0x0FD2E39EADA3EBA9, 0x08C8055E31C5D5C3
    .quad   0x96D8F684BDFC77BE, 0xB530E4F43B66D0E2, 0x184A88FF379652FD, 0x57CB23ECFAE804E1, 0x0FD2E39EADA3EBA9, 0x08C8055E31C5D5C3
/* k31 */
    .quad   0x0000000000000000, 0x0000000000000000, 0x0000000000000000, 0x0000000000000000, 0x0000000000000000, 0x0000000000000000
    .quad   0xBF0A71C71C91B406, 0x4D6D55D28B7638FD, 0x9D82F98E5F205AEE, 0xA27AA27B1D1A18D5, 0x02C3B2B2D2938E86, 0x0C7D13420B09807F
/* k32 */
    .quad   0xD7F9555555531C74, 0x21CFFFF748DAAAA8, 0x5A9AD1866C9BBE46, 0x4870A2210221D251, 0x4A0DB369C0A32AF1, 0x02B1CCC429FF56AF
    .quad   0xE205AAAAAAAC8E37, 0xFCDC000768795556, 0x0C96011A8A1537DD, 0x1C06A963F163406E, 0x010DF44C82A881E6, 0x174F45260F808FEB
/* k33 */
    .quad   0xA470BDA12F67F35C, 0xC0FE38E23327B425, 0xC9D3D0F2C6F0678D, 0x1C55C9935B5A982E, 0x27F6C0E2F0746764, 0x117C5E6E28AA9054
    .quad   0x0000000000000000, 0x0000000000000000, 0x0000000000000000, 0x0000000000000000, 0x0000000000000000, 0x0000000000000000
/* k40 */
    .quad   0x0162FFFFFA765ADF, 0x8F7BEA480083FB75, 0x561B3C2259E93611, 0x11E19FC1A9C875D5, 0xCA713EFC00367660, 0x03C6A03D41DA1151
    .quad   0x0162FFFFFA765ADF, 0x8F7BEA480083FB75, 0x561B3C2259E93611, 0x11E19FC1A9C875D5, 0xCA713EFC00367660, 0x03C6A03D41DA1151
/* Fp2.one, using k41 = k20 + k20 + k20 */
    .quad   0x760900000002FFFD, 0xEBF4000BC40C0002, 0x5F48985753C758BA, 0x77CE585370525745, 0x5C071A97A256EC6D, 0x15F65EC3FA80E493
    .quad   0x0000000000000000, 0x0000000000000000, 0x0000000000000000, 0x0000000000000000, 0x0000000000000000, 0x0000000000000000
/* k42 */
    .quad   0x66B10000003AFFC5, 0xCB1400E764EC0030, 0xA73E5EB56FA5D106, 0x8984C913A0FE09A9, 0x11E10AFB78AD7F13, 0x05429D0E3E918F52
    .quad   0x534DFFFFFFC4AAE6, 0x5397FF174C67FFCF, 0xBFF273EB870B251D, 0xDAF2827152870915, 0x393A9CBACA9E2DC3, 0x14BE74DBFAEE5748
/* R^3 mod p, R = 2^384, plain limbs (fpFromBytesL) */
925:
    .quad   0xED48AC6BD94CA1E0, 0x315F831E03A7ADF8, 0x9A53352A615E29DD, 0x34C04E5E921E1761, 0x2512D43565724728, 0x0AA6346091755D4D
/* |x| = 0xd201000000010000, the BLS parameter x = -|x|, 4 limbs (blsAbsX) */
926:
    .quad   0xD201000000010000, 0x0000000000000000, 0x0000000000000000, 0x0000000000000000
/* "H2C-OVERSIZE-DST-" (RFC 9380 section 5.3.3) */
930:
    .ascii  "H2C-OVERSIZE-DST-"
    .p2align 3
/* the DST of the signatures (Signatures.lean DST), as a ByteList: size, offset, count, bytes */
    .p2align 3
931:
    .quad   72, 24, 43
    .ascii  "BLS_SIG_BLS12381G2_XMD:SHA-256_SSWU_RO_POP_"
    .p2align 3
/* Fp12.frobeniusCoeff g = (1 + u)^((p - 1) / 6): g^0 to g^5, Montgomery form */
    .p2align 3
909:
    .quad   0x760900000002FFFD, 0xEBF4000BC40C0002, 0x5F48985753C758BA, 0x77CE585370525745, 0x5C071A97A256EC6D, 0x15F65EC3FA80E493
    .quad   0x0000000000000000, 0x0000000000000000, 0x0000000000000000, 0x0000000000000000, 0x0000000000000000, 0x0000000000000000
    .quad   0x07089552B319D465, 0xC6695F92B50A8313, 0x97E83CCCD117228F, 0xA35BAECAB2DC29EE, 0x1CE393EA5DAACE4D, 0x08F2220FB0FB66EB
    .quad   0xB2F66AAD4CE5D646, 0x5842A06BFC497CEC, 0xCF4895D42599D394, 0xC11B9CBA40A8E8D0, 0x2E3813CBE5A0DE89, 0x110EEFDA88847FAF
    .quad   0x0000000000000000, 0x0000000000000000, 0x0000000000000000, 0x0000000000000000, 0x0000000000000000, 0x0000000000000000
    .quad   0xCD03C9E48671F071, 0x5DAB22461FCDA5D2, 0x587042AFD3851B95, 0x8EB60EBE01BACB9E, 0x03F97D6E83D050D2, 0x18F0206554638741
    .quad   0x7BCFA7A25AA30FDA, 0xDC17DEC12A927E7C, 0x2F088DD86B4EBEF1, 0xD1CA2087DA74D4A7, 0x2DA2596696CEBC1D, 0x0E2B7EEDBBFD87D2
    .quad   0x7BCFA7A25AA30FDA, 0xDC17DEC12A927E7C, 0x2F088DD86B4EBEF1, 0xD1CA2087DA74D4A7, 0x2DA2596696CEBC1D, 0x0E2B7EEDBBFD87D2
    .quad   0x890DC9E4867545C3, 0x2AF322533285A5D5, 0x50880866309B7E2C, 0xA20D1B8C7E881024, 0x14E4F04FE2DB9068, 0x14E56D3F1564853A
    .quad   0x0000000000000000, 0x0000000000000000, 0x0000000000000000, 0x0000000000000000, 0x0000000000000000, 0x0000000000000000
    .quad   0x82D83CF50DBCE43F, 0xA2813E53DF9D018F, 0xC6F0CAA53C65E181, 0x7525CF528D50FE95, 0x4A85ED50F4798A6B, 0x171DA0FD6CF8EEBD
    .quad   0x3726C30AF242C66C, 0x7C2AC1AAD1B6FE70, 0xA04007FBBA4B14A2, 0xEF517C3266341429, 0x0095BA654ED2226B, 0x02E370ECCC86F7DD
/* the exponents of finalExponentiation: |x|, |x| + 1, (|x| + 1) / 3 */
927:
    .quad   0xD201000000010000, 0xD201000000010001, 0x460055555555AAAB
/* r, -r^-1 mod 2^64, 2^256 mod r, 2^512 mod r (Bls/Fr.lean Fr.params) */
    .p2align 3
940:
    .quad   0xFFFFFFFF00000001, 0x53BDA402FFFE5BFE, 0x3339D80809A1D805, 0x73EDA753299D7D48
    .quad   0xFFFFFFFEFFFFFFFF
    .quad   0x00000001FFFFFFFE, 0x5884B7FA00034802, 0x998C4FEFECBC4FF5, 0x1824B159ACC5056F
    .quad   0xC999E990F3F29C6D, 0x2B6CEDCB87925C23, 0x05D314967254398F, 0x0748D9D99F59FF11
/* r - 2, the exponent of Fr.inverse */
941:
    .quad   0xFFFFFFFEFFFFFFFF, 0x53BDA402FFFE5BFE, 0x3339D80809A1D805, 0x73EDA753299D7D48
/* r - 1, divided by the order for computeRootsOfUnity */
942:
    .quad   0xFFFFFFFF00000000, 0x53BDA402FFFE5BFE, 0x3339D80809A1D805, 0x73EDA753299D7D48
/* the domain separators of Kzg/Constants.lean, 16 bytes each */
945:
    .ascii  "FSBLOBVERIFY_V1_"
946:
    .ascii  "RCKZGBATCH___V1_"
947:
    .ascii  "RCKZGCBATCH__V1_"
/* Fp12.frobenius: the offset of each coefficient a_k in an element, then k */
    .p2align 2
932:
    .short  0, 0, 96, 2, 192, 4, 288, 1, 384, 3, 480, 5
    .p2align 3


/* Select the result from the completed candidates, including exact aliases. */
LOCAL_FUNCTION crypto_bls_g1_add_select
    ENTER   8
    mov     %rdi, %rbx
    mov     %rsi, %rbp
    lea     GA_X(%rdx), %r12
    mov     %rdx, %r13
    mov     $1, %r15d
    EQUAL   %r13, GA_S1, %r13, GA_S2, 48
    mov     $0, %r9d
    cmove   %r15, %r9
    EQUAL   %r13, GA_U1, %r13, GA_U2, 48
    mov     $0, %r10d
    cmove   %r15, %r10
    IS_ZERO %rbp, 96, 48
    mov     $0, %r11d
    cmove   %r15, %r11
    IS_ZERO %rbx, 96, 48
    mov     $0, %r8d
    cmove   %r15, %r8
    lea     900b+BLS_FP_RECORD_ONE(%rip), %rcx
    .irp i, 0, 8, 16, 24, 32, 40
    mov     \i(%rcx), %rax
    mov     %rax, GA_Z1Z1+\i(%r13)
    mov     %rax, GA_Z2Z2+\i(%r13)
    .endr
    ZERO    %r13, GA_U1, 48

    xor     %edi, %edi
    mov     $18, %r14d
83:
    mov     GA_X(%r13,%rdi), %rax
    mov     GA_H(%r13,%rdi), %rcx
    mov     GA_Z1Z1(%r13,%rdi), %rdx
    test    %r9, %r9
    cmovne  %rcx, %rdx
    test    %r10, %r10
    cmovne  %rdx, %rax
    mov     (%rbx,%rdi), %rcx
    test    %r11, %r11
    cmovne  %rcx, %rax
    mov     (%rbp,%rdi), %rcx
    test    %r8, %r8
    cmovne  %rcx, %rax
    mov     %rax, (%r12,%rdi)
    add     $8, %rdi
    sub     $1, %r14
    jnz     83b
    mov     $CRYPTO_OK, %eax
    LEAVE   8
END_FUNCTION crypto_bls_g1_add_select

    .p2align 3
/* Temporary migration entry: (a, b, result) -> CRYPTO_OK; result is disjoint. */
LOCAL_FUNCTION crypto_bls_fp_add_standard
    UNWIND_END_PROLOGUE
    mov     %rdi, %rax
    mov     %rdx, %rdi
    mov     %rsi, %rdx
    mov     %rax, %rsi
    mov     (%rsi), %rax
    mov     8(%rsi), %rcx
    mov     16(%rsi), %r8
    mov     24(%rsi), %r9
    mov     32(%rsi), %r10
    mov     40(%rsi), %r11
    add     (%rdx), %rax
    adc     8(%rdx), %rcx
    adc     16(%rdx), %r8
    adc     24(%rdx), %r9
    adc     32(%rdx), %r10
    adc     40(%rdx), %r11
    sbb     %rsi, %rsi                      /* -1 on a carry out */
    mov     %rax, (%rdi)                    /* the sum, then the sum - p when it is p or more */
    mov     %rcx, 8(%rdi)
    mov     %r8, 16(%rdi)
    mov     %r9, 24(%rdi)
    mov     %r10, 32(%rdi)
    mov     %r11, 40(%rdi)
    sub     899f(%rip), %rax
    sbb     899f+8(%rip), %rcx
    sbb     899f+16(%rip), %r8
    sbb     899f+24(%rip), %r9
    sbb     899f+32(%rip), %r10
    sbb     899f+40(%rip), %r11
    sbb     $0, %rsi                        /* borrow when sum < p and no carry out */
    cmovc   (%rdi), %rax
    cmovc   8(%rdi), %rcx
    cmovc   16(%rdi), %r8
    cmovc   24(%rdi), %r9
    cmovc   32(%rdi), %r10
    cmovc   40(%rdi), %r11
    mov     %rax, (%rdi)
    mov     %rcx, 8(%rdi)
    mov     %r8, 16(%rdi)
    mov     %r9, 24(%rdi)
    mov     %r10, 32(%rdi)
    mov     %r11, 40(%rdi)
    xor     %eax, %eax
    ret
END_FUNCTION crypto_bls_fp_add_standard
    .p2align 3
899:
    BLS_FP_MODULUS

    .p2align 3
/* Temporary migration entry: (a, b, result) -> CRYPTO_OK; result is disjoint. */
LOCAL_FUNCTION crypto_bls_fp_sub_standard
    UNWIND_END_PROLOGUE
    mov     %rdi, %rax
    mov     %rdx, %rdi
    mov     %rsi, %rdx
    mov     %rax, %rsi
    mov     (%rsi), %rax
    mov     8(%rsi), %rcx
    mov     16(%rsi), %r8
    mov     24(%rsi), %r9
    mov     32(%rsi), %r10
    mov     40(%rsi), %r11
    sub     (%rdx), %rax
    sbb     8(%rdx), %rcx
    sbb     16(%rdx), %r8
    sbb     24(%rdx), %r9
    sbb     32(%rdx), %r10
    sbb     40(%rdx), %r11
    sbb     %rsi, %rsi                      /* all ones on borrow */
    mov     897f(%rip), %rdx
    and     %rsi, %rdx
    add     %rdx, %rax
    mov     %rax, (%rdi)
    sbb     %rax, %rax                      /* save carry across and */
    mov     897f+8(%rip), %rdx
    and     %rsi, %rdx
    neg     %rax                           /* restore carry */
    adc     %rdx, %rcx
    mov     %rcx, 8(%rdi)
    sbb     %rax, %rax                      /* save carry across and */
    mov     897f+16(%rip), %rdx
    and     %rsi, %rdx
    neg     %rax                           /* restore carry */
    adc     %rdx, %r8
    mov     %r8, 16(%rdi)
    sbb     %rax, %rax                      /* save carry across and */
    mov     897f+24(%rip), %rdx
    and     %rsi, %rdx
    neg     %rax                           /* restore carry */
    adc     %rdx, %r9
    mov     %r9, 24(%rdi)
    sbb     %rax, %rax                      /* save carry across and */
    mov     897f+32(%rip), %rdx
    and     %rsi, %rdx
    neg     %rax                           /* restore carry */
    adc     %rdx, %r10
    mov     %r10, 32(%rdi)
    sbb     %rax, %rax                      /* save carry across and */
    mov     897f+40(%rip), %rdx
    and     %rsi, %rdx
    neg     %rax                           /* restore carry */
    adc     %rdx, %r11
    mov     %r11, 40(%rdi)
    xor     %eax, %eax
    ret
END_FUNCTION crypto_bls_fp_sub_standard
    .p2align 3
897:
    BLS_FP_MODULUS

/* Staged standard entry, with its own multiplication body. */
    .p2align 3
LOCAL_FUNCTION crypto_bls_fp_mul_standard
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
    sub     $8, %rsp
    UNWIND_ALLOC 8
    UNWIND_END_PROLOGUE
    mov     %rdx, (%rsp)
    mov     %rsi, %rdx
    mov     %rdi, %rsi
    mov     %rdx, %rbx
    xor     %r8d, %r8d
    xor     %r9d, %r9d
    xor     %r10d, %r10d
    xor     %r11d, %r11d
    xor     %r12d, %r12d
    xor     %r13d, %r13d
    xor     %r14d, %r14d
.ifdef CRYPTO_ADX
    .irp off, 0, 8, 16, 24, 32, 40          /* the x variant: mulx, and the carry chains of adcx and adox */
    mov     \off(%rbx), %rdx                /* T += a * b_i */
    xor     %r15d, %r15d                    /* CF and OF clear */
    mulx    (%rsi), %rax, %rbp
    adcx    %rax, %r8
    adox    %rbp, %r9
    mulx    8(%rsi), %rax, %rbp
    adcx    %rax, %r9
    adox    %rbp, %r10
    mulx    16(%rsi), %rax, %rbp
    adcx    %rax, %r10
    adox    %rbp, %r11
    mulx    24(%rsi), %rax, %rbp
    adcx    %rax, %r11
    adox    %rbp, %r12
    mulx    32(%rsi), %rax, %rbp
    adcx    %rax, %r12
    adox    %rbp, %r13
    mulx    40(%rsi), %rax, %rbp
    adcx    %rax, %r13
    adox    %rbp, %r14
    mov     $0, %eax
    adcx    %rax, %r14
    adox    %rax, %r15
    adcx    %rax, %r15
    mov     %r8, %rdx                       /* q = T0 * -p^-1 mod 2^64 */
    imul    898f+BLS_FP_RECORD_INVERSE(%rip), %rdx
    xor     %eax, %eax                      /* T = (T + q * p) / 2^64 */
    mulx    898f(%rip), %rax, %rbp
    adcx    %rax, %r8
    adox    %rbp, %r9
    mulx    898f+8(%rip), %rax, %rbp
    adcx    %rax, %r9
    adox    %rbp, %r10
    mulx    898f+16(%rip), %rax, %rbp
    adcx    %rax, %r10
    adox    %rbp, %r11
    mulx    898f+24(%rip), %rax, %rbp
    adcx    %rax, %r11
    adox    %rbp, %r12
    mulx    898f+32(%rip), %rax, %rbp
    adcx    %rax, %r12
    adox    %rbp, %r13
    mulx    898f+40(%rip), %rax, %rbp
    adcx    %rax, %r13
    adox    %rbp, %r14
    mov     $0, %eax
    adcx    %rax, %r14
    adox    %rax, %r15
    adcx    %rax, %r15
    mov     %r9, %r8
    mov     %r10, %r9
    mov     %r11, %r10
    mov     %r12, %r11
    mov     %r13, %r12
    mov     %r14, %r13
    mov     %r15, %r14
    .endr
.else
    .irp off, 0, 8, 16, 24, 32, 40
    xor     %r15d, %r15d
    mov     \off(%rbx), %rcx                /* T += a * b_i */
    mov     (%rsi), %rax
    mul     %rcx
    add     %rax, %r8
    adc     $0, %rdx
    mov     %rdx, %rbp
    mov     8(%rsi), %rax
    mul     %rcx
    add     %rbp, %rax
    adc     $0, %rdx
    add     %rax, %r9
    adc     $0, %rdx
    mov     %rdx, %rbp
    mov     16(%rsi), %rax
    mul     %rcx
    add     %rbp, %rax
    adc     $0, %rdx
    add     %rax, %r10
    adc     $0, %rdx
    mov     %rdx, %rbp
    mov     24(%rsi), %rax
    mul     %rcx
    add     %rbp, %rax
    adc     $0, %rdx
    add     %rax, %r11
    adc     $0, %rdx
    mov     %rdx, %rbp
    mov     32(%rsi), %rax
    mul     %rcx
    add     %rbp, %rax
    adc     $0, %rdx
    add     %rax, %r12
    adc     $0, %rdx
    mov     %rdx, %rbp
    mov     40(%rsi), %rax
    mul     %rcx
    add     %rbp, %rax
    adc     $0, %rdx
    add     %rax, %r13
    adc     $0, %rdx
    add     %rdx, %r14
    adc     $0, %r15
    mov     %r8, %rcx                       /* q = T0 * -p^-1 mod 2^64 */
    imul    898f+BLS_FP_RECORD_INVERSE(%rip), %rcx
    mov     898f(%rip), %rax                /* T = (T + q * p) / 2^64 */
    mul     %rcx
    add     %rax, %r8
    adc     $0, %rdx
    mov     %rdx, %rbp
    mov     898f+8(%rip), %rax
    mul     %rcx
    add     %rbp, %rax
    adc     $0, %rdx
    add     %r9, %rax
    adc     $0, %rdx
    mov     %rax, %r8
    mov     %rdx, %rbp
    mov     898f+16(%rip), %rax
    mul     %rcx
    add     %rbp, %rax
    adc     $0, %rdx
    add     %r10, %rax
    adc     $0, %rdx
    mov     %rax, %r9
    mov     %rdx, %rbp
    mov     898f+24(%rip), %rax
    mul     %rcx
    add     %rbp, %rax
    adc     $0, %rdx
    add     %r11, %rax
    adc     $0, %rdx
    mov     %rax, %r10
    mov     %rdx, %rbp
    mov     898f+32(%rip), %rax
    mul     %rcx
    add     %rbp, %rax
    adc     $0, %rdx
    add     %r12, %rax
    adc     $0, %rdx
    mov     %rax, %r11
    mov     %rdx, %rbp
    mov     898f+40(%rip), %rax
    mul     %rcx
    add     %rbp, %rax
    adc     $0, %rdx
    add     %r13, %rax
    adc     $0, %rdx
    mov     %rax, %r12
    mov     %r14, %r13
    add     %rdx, %r13
    adc     $0, %r15
    mov     %r15, %r14
    .endr
.endif
    mov     %r8, %rax                       /* T - p when T >= p */
    sub     898f(%rip), %rax
    mov     %r9, %rcx
    sbb     898f+8(%rip), %rcx
    mov     %r10, %rdx
    sbb     898f+16(%rip), %rdx
    mov     %r11, %rsi
    sbb     898f+24(%rip), %rsi
    mov     %r12, %rbx
    sbb     898f+32(%rip), %rbx
    mov     %r13, %rbp
    sbb     898f+40(%rip), %rbp
    sbb     $0, %r14
    cmovae  %rax, %r8
    cmovae  %rcx, %r9
    cmovae  %rdx, %r10
    cmovae  %rsi, %r11
    cmovae  %rbx, %r12
    cmovae  %rbp, %r13
    mov     (%rsp), %rdi                    /* result */
    mov     %r8, (%rdi)
    mov     %r9, 8(%rdi)
    mov     %r10, 16(%rdi)
    mov     %r11, 24(%rdi)
    mov     %r12, 32(%rdi)
    mov     %r13, 40(%rdi)
    xor     %eax, %eax
    UNWIND_BEGIN_EPILOGUE
    add     $8, %rsp
    UNWIND_FREE 8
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
END_FUNCTION crypto_bls_fp_mul_standard

    .p2align 3
898:
    BLS_FP_MODULUS
    .quad   0x89F3FFFCFFFCFFFD

/* Standard ABI: disjoint point and result. */
.set GD_U, 48
LOCAL_FUNCTION crypto_bls_g1_double
    ENTER   488
    mov     %rsi, %rbx
    mov     %rdi, %rbp
    C3      crypto_bls_fp_mul_standard, %rbp, 0, %rbp, 0, %rsp, GD_A
    C3      crypto_bls_fp_mul_standard, %rbp, 48, %rbp, 48, %rsp, GD_B
    C3      crypto_bls_fp_mul_standard, %rsp, GD_B, %rsp, GD_B, %rsp, GD_C
    C3      crypto_bls_fp_add_standard, %rbp, 0, %rsp, GD_B, %rsp, GD_T
    C3      crypto_bls_fp_mul_standard, %rsp, GD_T, %rsp, GD_T, %rsp, GD_U
    C3      crypto_bls_fp_sub_standard, %rsp, GD_U, %rsp, GD_A, %rsp, GD_T
    C3      crypto_bls_fp_sub_standard, %rsp, GD_T, %rsp, GD_C, %rsp, GD_U
    C3      crypto_bls_fp_add_standard, %rsp, GD_U, %rsp, GD_U, %rsp, GD_D
    C3      crypto_bls_fp_add_standard, %rsp, GD_A, %rsp, GD_A, %rsp, GD_E
    C3      crypto_bls_fp_add_standard, %rsp, GD_E, %rsp, GD_A, %rsp, GD_U
    C3      crypto_bls_fp_mul_standard, %rsp, GD_U, %rsp, GD_U, %rsp, GD_F
    C3      crypto_bls_fp_add_standard, %rsp, GD_D, %rsp, GD_D, %rsp, GD_T
    C3      crypto_bls_fp_sub_standard, %rsp, GD_F, %rsp, GD_T, %rsp, GD_X
    C3      crypto_bls_fp_sub_standard, %rsp, GD_D, %rsp, GD_X, %rsp, GD_T
    C3      crypto_bls_fp_mul_standard, %rsp, GD_U, %rsp, GD_T, %rsp, GD_F
    C3      crypto_bls_fp_add_standard, %rsp, GD_C, %rsp, GD_C, %rsp, GD_T
    C3      crypto_bls_fp_add_standard, %rsp, GD_T, %rsp, GD_T, %rsp, GD_E
    C3      crypto_bls_fp_add_standard, %rsp, GD_E, %rsp, GD_E, %rsp, GD_T
    C3      crypto_bls_fp_sub_standard, %rsp, GD_F, %rsp, GD_T, %rsp, GD_Y
    C3      crypto_bls_fp_add_standard, %rbp, 48, %rbp, 48, %rsp, GD_T
    C3      crypto_bls_fp_mul_standard, %rsp, GD_T, %rbp, 96, %rsp, GD_Z
    IS_ZERO %rbp, 96, 48
    .irp    off, 0, 8, 16, 24, 32, 40, 48, 56, 64, 72, 80, 88, 96, 104, 112, 120, 128, 136
    mov     GD_X+\off(%rsp), %rax
    mov     \off(%rbp), %r9
    cmovz   %r9, %rax
    mov     %rax, \off(%rbx)
    .endr
    xor     %eax, %eax
    LEAVE   488
END_FUNCTION crypto_bls_g1_double

    .p2align 3
/* Temporary standard entry: (a, result) -> CRYPTO_OK; operands are disjoint. */
LOCAL_FUNCTION crypto_bls_fp_neg
    UNWIND_END_PROLOGUE
    mov     %rdi, %rax
    mov     %rsi, %rdi
    mov     %rax, %rsi
    mov     (%rsi), %rax
    or      8(%rsi), %rax
    or      16(%rsi), %rax
    or      24(%rsi), %rax
    or      32(%rsi), %rax
    or      40(%rsi), %rax
    neg     %rax                           /* carry is set when a != 0 */
    sbb     %rdx, %rdx                     /* all ones when a != 0 */
    mov     896f(%rip), %rax
    mov     896f+8(%rip), %rcx
    mov     896f+16(%rip), %r8
    mov     896f+24(%rip), %r9
    mov     896f+32(%rip), %r10
    mov     896f+40(%rip), %r11
    sub     (%rsi), %rax
    sbb     8(%rsi), %rcx
    sbb     16(%rsi), %r8
    sbb     24(%rsi), %r9
    sbb     32(%rsi), %r10
    sbb     40(%rsi), %r11
    and     %rdx, %rax
    and     %rdx, %rcx
    and     %rdx, %r8
    and     %rdx, %r9
    and     %rdx, %r10
    and     %rdx, %r11
    mov     %rax, (%rdi)
    mov     %rcx, 8(%rdi)
    mov     %r8, 16(%rdi)
    mov     %r9, 24(%rdi)
    mov     %r10, 32(%rdi)
    mov     %r11, 40(%rdi)
    xor     %eax, %eax
    ret
END_FUNCTION crypto_bls_fp_neg
    .p2align 3
896:
    BLS_FP_MODULUS

/* Staged common ABI: crypto_bls_fp_canonical(a, result). */
LOCAL_FUNCTION crypto_bls_fp_canonical
    ENTER   56
    movq    $1, 0(%rsp)
    movq    $0, 8(%rsp)
    movq    $0, 16(%rsp)
    movq    $0, 24(%rsp)
    movq    $0, 32(%rsp)
    movq    $0, 40(%rsp)
    mov     %rsi, %rdx
    mov     %rsp, %rsi
    call    crypto_bls_fp_mul_standard
    LEAVE   56
END_FUNCTION crypto_bls_fp_canonical

/* Input-first ABI; the result is disjoint from the encoded bytes. */
LOCAL_FUNCTION crypto_bls_fp_from_bytes
    ENTER   FB_SIZE
    mov     %rsi, %rbx
    .irp i, 0, 1, 2, 3, 4, 5
    mov     40-8*\i(%rdi), %rax
    bswap   %rax
    mov     %rax, FB_N+8*\i(%rsp)
    .endr
    mov     FB_N(%rsp), %rax                /* below p? */
    sub     897f(%rip), %rax
    mov     FB_N+8(%rsp), %rax
    sbb     897f+8(%rip), %rax
    mov     FB_N+16(%rsp), %rax
    sbb     897f+16(%rip), %rax
    mov     FB_N+24(%rsp), %rax
    sbb     897f+24(%rip), %rax
    mov     FB_N+32(%rsp), %rax
    sbb     897f+32(%rip), %rax
    mov     FB_N+40(%rsp), %rax
    sbb     897f+40(%rip), %rax
    jnc     9f
    lea     FB_N(%rsp), %rdi                /* n * R^2 / R */
    lea     897f+BLS_FP_RECORD_R2(%rip), %rsi
    mov     %rbx, %rdx
    call    crypto_bls_fp_mul_standard
    mov     $CRYPTO_OK, %eax
    LEAVE   FB_SIZE
9:  mov     $CRYPTO_INVALID_ENCODING, %eax
    LEAVE   FB_SIZE
END_FUNCTION crypto_bls_fp_from_bytes

    .p2align 3
897:
    BLS_FP_MODULUS
    .quad   0x89F3FFFCFFFCFFFD
    .quad   0x760900000002FFFD, 0xEBF4000BC40C0002, 0x5F48985753C758BA, 0x77CE585370525745, 0x5C071A97A256EC6D, 0x15F65EC3FA80E493
    .quad   0xF4DF1F341C341746, 0x0A76E6A609D104F1, 0x8DE5476C4C95B6D5, 0x67EB88A9939D83C0, 0x9A793E85B519952D, 0x11988FE592CAE3AA

/* Standard input-first Fp2 sign-bit entry. */
LOCAL_FUNCTION crypto_bls_fp2_sign_bit
    ENTER   8
    mov     %rsi, %rbx
    mov     %rdi, %rbp
    C2      crypto_bls_fp_sign_bit, %rbp, 0, %rsp, 0
    mov     (%rsp), %r12
    C2      crypto_bls_fp_sign_bit, %rbp, 48, %rsp, 0
    IS_ZERO %rbp, 48, 48
    mov     (%rsp), %rax
    cmovz   %r12, %rax
    mov     %rax, (%rbx)
    xor     %eax, %eax
    LEAVE   8
END_FUNCTION crypto_bls_fp2_sign_bit

/* Staged (base, exponent, result) entry; table slot zero is dead scratch after setup. */
    .p2align 3
.macro SET_ONE_POW_STANDARD rd, od
    lea     900b+BLS_FP_RECORD_ONE(%rip), %rcx
    lea     \od(\rd), %rdx
    .irp i, 0, 8, 16, 24, 32, 40
    mov     \i(%rcx), %rax
    mov     %rax, \i(%rdx)
    .endr
.endm
LOCAL_FUNCTION crypto_bls_fp_pow
    ENTER   FW_SIZE
    mov     %rdx, %rbx
    mov     %rsi, %rbp
    SET_ONE_POW_STANDARD %rsp, FW_TAB                    /* the table: base^0 to base^15 */
    COPY    %rsp, FW_TAB + 48, %rdi, 0, 48
    lea     (FW_TAB + 96)(%rsp), %r13
    mov     $2, %r12d
0:  lea     -48(%r13), %rdi
    lea     (FW_TAB + 48)(%rsp), %rsi
    mov     %r13, %rdx
    call    crypto_bls_fp_mul_standard
    add     $48, %r13
    add     $1, %r12
    cmp     $16, %r12
    jb      0b
    mov     $95, %r12d                      /* nibble index */
1:  mov     %r12, %rcx                      /* skip the zero nibbles above the top one */
    shr     $4, %rcx
    mov     (%rbp,%rcx,8), %rax
    mov     %r12, %rcx
    shl     $2, %rcx
    shr     %cl, %rax
    and     $15, %eax
    jnz     2f
    sub     $1, %r12
    jns     1b
    SET_ONE_POW_STANDARD %rsp, FW_ACC                    /* e = 0: 1 */
    jmp     4f
2:  imul    $48, %rax, %rax                 /* acc = base^n for the top nibble */
    lea     FW_TAB(%rsp,%rax), %r13
    COPY    %rsp, FW_ACC, %r13, 0, 48
    sub     $1, %r12
    js      4f
3:
    lea     FW_ACC(%rsp), %rdi
    mov     %rdi, %rsi
    lea     FW_TAB(%rsp), %rdx
    call    crypto_bls_fp_mul_standard
    lea     FW_TAB(%rsp), %rdi
    mov     %rdi, %rsi
    lea     FW_ACC(%rsp), %rdx
    call    crypto_bls_fp_mul_standard
    lea     FW_ACC(%rsp), %rdi
    mov     %rdi, %rsi
    lea     FW_TAB(%rsp), %rdx
    call    crypto_bls_fp_mul_standard
    lea     FW_TAB(%rsp), %rdi
    mov     %rdi, %rsi
    lea     FW_ACC(%rsp), %rdx
    call    crypto_bls_fp_mul_standard
    mov     %r12, %rcx
    shr     $4, %rcx
    mov     (%rbp,%rcx,8), %rax
    mov     %r12, %rcx
    shl     $2, %rcx
    shr     %cl, %rax
    and     $15, %eax
    jz      31f
    imul    $48, %rax, %rax
    lea     FW_TAB(%rsp,%rax), %rsi
    lea     FW_ACC(%rsp), %rdi
    lea     FW_TAB(%rsp), %rdx
    call    crypto_bls_fp_mul_standard
    COPY    %rsp, FW_ACC, %rsp, FW_TAB, 48
31: sub     $1, %r12
    jns     3b
4:  COPY    %rbx, 0, %rsp, FW_ACC, 48
    xor     %eax, %eax
    LEAVE   FW_SIZE
END_FUNCTION crypto_bls_fp_pow

/* crypto_bls_fp2_neg(a, result): -a with disjoint buffers; returns CRYPTO_OK. */
LOCAL_FUNCTION crypto_bls_fp2_neg
    ENTER   8
    mov     %rdi, %rbx
    mov     %rsi, %rbp
    C2      crypto_bls_fp_neg, %rbx, 0, %rbp, 0
    C2      crypto_bls_fp_neg, %rbx, 48, %rbp, 48
    LEAVE   8
END_FUNCTION crypto_bls_fp2_neg

/* crypto_bls_g2_neg(point, result) -> status: (X, -Y, Z) (G2.neg), with disjoint points. */
LOCAL_FUNCTION crypto_bls_g2_neg
    ENTER   8
    mov     %rsi, %rbx
    mov     %rdi, %rbp
    COPY    %rbx, 0, %rbp, 0, 96
    COPY    %rbx, 192, %rbp, 192, 96
    C2      crypto_bls_fp2_neg, %rbp, 96, %rbx, 96
    LEAVE   8
END_FUNCTION crypto_bls_g2_neg

/* crypto_bls_fp6_neg(a, result): -a (Fp6.neg) with disjoint buffers. Returns CRYPTO_OK. */
LOCAL_FUNCTION crypto_bls_fp6_neg
    ENTER   8
    mov     %rdi, %rbx
    mov     %rsi, %rbp
    C2      crypto_bls_fp2_neg, %rbx, 0, %rbp, 0
    C2      crypto_bls_fp2_neg, %rbx, 96, %rbp, 96
    C2      crypto_bls_fp2_neg, %rbx, 192, %rbp, 192
    LEAVE   8
END_FUNCTION crypto_bls_fp6_neg

/* Keep the call displacement identical with and without the ADX field routines. */
/* crypto_bls_fp12_conjugate(a, result): (a0, -a1), with disjoint buffers. */
LOCAL_FUNCTION crypto_bls_fp12_conjugate
    ENTER   8
    mov     %rsi, %rbx
    mov     %rdi, %rbp
    COPY    %rbx, 0, %rbp, 0, 288
    C2      crypto_bls_fp6_neg, %rbp, 288, %rbx, 288
    LEAVE   8
END_FUNCTION crypto_bls_fp12_conjugate

/*
 * crypto_kzg_batch_inverse(in, &n, out): out[i] = 1 / in[i], and 0 for 0
 * (Fr.batchInverse): the products of the nonzero values before each one, one
 * inversion, then the walk back. out is disjoint from both inputs.
 */
.set BI_P, 0
.set BI_S, 32
.set BI_SIZE, 72
LOCAL_FUNCTION crypto_kzg_batch_inverse
    ENTER   BI_SIZE
    mov     %rdx, %rbx
    mov     %rdi, %rbp
    mov     (%rsi), %r12
    SET_FR_ONE %rsp, BI_P, 940b
    xor     %r13d, %r13d
1:  cmp     %r12, %r13                      /* out[i] = pre, the product of the nonzero values before i */
    jae     3f
    mov     %r13, %r14
    shl     $5, %r14
    lea     (%rbx,%r14), %r15
    add     %rbp, %r14
    .irp i, 0, 8, 16, 24
    mov     BI_P+\i(%rsp), %rax
    mov     %rax, 0+\i(%r15)
    .endr
    mov     (%r14), %rax
    or      8(%r14), %rax
    or      16(%r14), %rax
    or      24(%r14), %rax
    jz      2f
    RMUL    %rsp, BI_S, %rsp, BI_P, %r14, 0
    .irp i, 0, 8, 16, 24
    mov     BI_S+\i(%rsp), %rax
    mov     %rax, BI_P+\i(%rsp)
    .endr
2:  add     $1, %r13
    jmp     1b
3:  C2      crypto_kzg_fr_inverse, %rsp, BI_P, %rsp, BI_S  /* s = 1 / the product */
4:  test    %r13, %r13
    jz      9f
    sub     $1, %r13
    mov     %r13, %r14
    shl     $5, %r14
    lea     (%rbx,%r14), %r15
    add     %rbp, %r14
    mov     (%r14), %rax
    or      8(%r14), %rax
    or      16(%r14), %rax
    or      24(%r14), %rax
    jnz     5f
    xor     %eax, %eax
    .irp i, 0, 8, 16, 24
    mov     %rax, \i(%r15)
    .endr
    jmp     4b
5:  RMUL    %rsp, BI_P, %r15, 0, %rsp, BI_S   /* out[i] = pre s; s = s in[i] */
    .irp i, 0, 8, 16, 24
    mov     BI_P+\i(%rsp), %rax
    mov     %rax, 0+\i(%r15)
    .endr
    RMUL    %rsp, BI_P, %rsp, BI_S, %r14, 0
    .irp i, 0, 8, 16, 24
    mov     BI_P+\i(%rsp), %rax
    mov     %rax, BI_S+\i(%rsp)
    .endr
    jmp     4b
9:  xor     %eax, %eax
    LEAVE   BI_SIZE
END_FUNCTION crypto_kzg_batch_inverse

    /* Keep the linked field wrappers after the batch loop at their original offsets. */
    .space  41, 0x90

    .p2align 3
.Lkzg_u64_7:
    .quad 7
.Lkzg_u64_4096:
    .quad 4096

/* In-place bit reversal. Arguments are array, &n, &size. */
LOCAL_FUNCTION crypto_kzg_bit_reversal
    mov     (%rsi), %rsi
    mov     (%rdx), %rdx
    ENTER   8
    test    %rdx, %rdx                     /* zero-sized entries need no loads or stores */
    jz      6f
    mov     %rdi, %rbx
    mov     %rsi, %rbp
    mov     %rdx, %r12
    bsr     %rbp, %r13                      /* log2 n */
    xor     %r14d, %r14d                    /* i */
1:  mov     %r14, %rax                      /* j = rev(i): reverseBitsAux */
    xor     %r15d, %r15d
    mov     %r13, %rcx
2:  test    %rcx, %rcx
    jz      3f
    mov     %eax, %edx
    and     $1, %edx
    lea     (%rdx,%r15,2), %r15              /* append the low bit of rax */
    shr     $1, %rax
    sub     $1, %rcx
    jmp     2b
3:  cmp     %r15, %r14
    jae     5f
    mov     %r14, %rsi                      /* swap entries i and j */
    imul    %r12, %rsi
    add     %rbx, %rsi
    mov     %r15, %rdi
    imul    %r12, %rdi
    add     %rbx, %rdi
    mov     %r12, %rcx
4:  mov     (%rsi), %rax
    mov     (%rdi), %rdx
    mov     %rdx, (%rsi)
    mov     %rax, (%rdi)
    add     $8, %rsi
    add     $8, %rdi
    sub     $8, %rcx
    jnz     4b
5:  inc     %r14
    cmp     %rbp, %r14
    jb      1b
6:  xor     %eax, %eax
    LEAVE   8
END_FUNCTION crypto_kzg_bit_reversal

    .p2align 3
981:
    .quad 64
982:
    .quad 128
983:
    .quad 4096
984:
    .quad 8192
985:
    .quad 32
986:
    .quad 144

    .p2align 3
/* crypto_bls_fp2_add(a, b, result): coefficientwise addition into disjoint output. */
LOCAL_FUNCTION crypto_bls_fp2_add
    push    %rbx
    UNWIND_PUSH %rbx
    push    %rbp
    UNWIND_PUSH %rbp
    push    %r12
    UNWIND_PUSH %r12
    UNWIND_END_PROLOGUE
    mov     %rdi, %rbx
    mov     %rsi, %rbp
    mov     %rdx, %r12
    call    crypto_bls_fp_add_standard
    C3      crypto_bls_fp_add_standard, %rbx, 48, %rbp, 48, %r12, 48
    UNWIND_BEGIN_EPILOGUE
    pop     %r12
    UNWIND_POP %r12
    pop     %rbp
    UNWIND_POP %rbp
    pop     %rbx
    UNWIND_POP %rbx
    UNWIND_END_EPILOGUE
    ret
END_FUNCTION crypto_bls_fp2_add

    .p2align 3
/* crypto_bls_fp2_sub(a, b, result): coefficientwise subtraction into disjoint output. */
LOCAL_FUNCTION crypto_bls_fp2_sub
    push    %rbx
    UNWIND_PUSH %rbx
    push    %rbp
    UNWIND_PUSH %rbp
    push    %r12
    UNWIND_PUSH %r12
    UNWIND_END_PROLOGUE
    mov     %rdi, %rbx
    mov     %rsi, %rbp
    mov     %rdx, %r12
    call    crypto_bls_fp_sub_standard
    C3      crypto_bls_fp_sub_standard, %rbx, 48, %rbp, 48, %r12, 48
    UNWIND_BEGIN_EPILOGUE
    pop     %r12
    UNWIND_POP %r12
    pop     %rbp
    UNWIND_POP %rbp
    pop     %rbx
    UNWIND_POP %rbx
    UNWIND_END_EPILOGUE
    ret
END_FUNCTION crypto_bls_fp2_sub

    .p2align 3
/* crypto_bls_fp2_mul_nr(a, result): multiply by 1 + u into disjoint output. */
LOCAL_FUNCTION crypto_bls_fp2_mul_nr
    push    %rbx
    UNWIND_PUSH %rbx
    push    %rbp
    UNWIND_PUSH %rbp
    push    %r12
    UNWIND_PUSH %r12
    UNWIND_END_PROLOGUE
    mov     %rdi, %rbx
    mov     %rsi, %r12
    lea     48(%rdi), %rbp
    mov     %rbp, %rsi
    mov     %r12, %rdx
    call    crypto_bls_fp_sub_standard
    C3      crypto_bls_fp_add_standard, %rbx, 0, %rbp, 0, %r12, 48
    UNWIND_BEGIN_EPILOGUE
    pop     %r12
    UNWIND_POP %r12
    pop     %rbp
    UNWIND_POP %rbp
    pop     %rbx
    UNWIND_POP %rbx
    UNWIND_END_EPILOGUE
    ret
END_FUNCTION crypto_bls_fp2_mul_nr

    .p2align 3
/* crypto_bls_fp2_mul_fp(a, k, result): multiply by the embedded scalar into disjoint output. */
LOCAL_FUNCTION crypto_bls_fp2_mul_fp
    push    %rbx
    UNWIND_PUSH %rbx
    push    %rbp
    UNWIND_PUSH %rbp
    push    %r12
    UNWIND_PUSH %r12
    UNWIND_END_PROLOGUE
    mov     %rdi, %rbx
    mov     %rsi, %rbp
    mov     %rdx, %r12
    call    crypto_bls_fp_mul_standard
    C3      crypto_bls_fp_mul_standard, %rbx, 48, %rbp, 0, %r12, 48
    UNWIND_BEGIN_EPILOGUE
    pop     %r12
    UNWIND_POP %r12
    pop     %rbp
    UNWIND_POP %rbp
    pop     %rbx
    UNWIND_POP %rbx
    UNWIND_END_EPILOGUE
    ret
END_FUNCTION crypto_bls_fp2_mul_fp

    .p2align 3
/* crypto_bls_fp6_add(a, b, result): add three Fp2 coefficients into disjoint output. */
LOCAL_FUNCTION crypto_bls_fp6_add
    push    %rbx
    UNWIND_PUSH %rbx
    push    %rbp
    UNWIND_PUSH %rbp
    push    %r12
    UNWIND_PUSH %r12
    UNWIND_END_PROLOGUE
    mov     %rdi, %rbx
    mov     %rsi, %rbp
    mov     %rdx, %r12
    call    crypto_bls_fp2_add
    C3      crypto_bls_fp2_add, %rbx, 96, %rbp, 96, %r12, 96
    C3      crypto_bls_fp2_add, %rbx, 192, %rbp, 192, %r12, 192
    UNWIND_BEGIN_EPILOGUE
    pop     %r12
    UNWIND_POP %r12
    pop     %rbp
    UNWIND_POP %rbp
    pop     %rbx
    UNWIND_POP %rbx
    UNWIND_END_EPILOGUE
    ret
END_FUNCTION crypto_bls_fp6_add

    .p2align 3
/* crypto_bls_fp6_sub(a, b, result): subtract three Fp2 coefficients into disjoint output. */
LOCAL_FUNCTION crypto_bls_fp6_sub
    push    %rbx
    UNWIND_PUSH %rbx
    push    %rbp
    UNWIND_PUSH %rbp
    push    %r12
    UNWIND_PUSH %r12
    UNWIND_END_PROLOGUE
    mov     %rdi, %rbx
    mov     %rsi, %rbp
    mov     %rdx, %r12
    call    crypto_bls_fp2_sub
    C3      crypto_bls_fp2_sub, %rbx, 96, %rbp, 96, %r12, 96
    C3      crypto_bls_fp2_sub, %rbx, 192, %rbp, 192, %r12, 192
    UNWIND_BEGIN_EPILOGUE
    pop     %r12
    UNWIND_POP %r12
    pop     %rbp
    UNWIND_POP %rbp
    pop     %rbx
    UNWIND_POP %rbx
    UNWIND_END_EPILOGUE
    ret
END_FUNCTION crypto_bls_fp6_sub

/*
 * crypto_kzg_interpolate(interp, shift, evals, work): the 64 coefficients of
 * the polynomial with the 64 values evals on the coset of shift
 * (interpolateCosetEvals): the inverse FFT of the bit-reversed values over
 * the 64-th roots of unity, then shiftVals by 1 / shift. work holds 2080
 * bytes; interp is not evals.
 */
.set IP_R, 0
.set IP_H, 2048
LOCAL_FUNCTION crypto_kzg_interpolate
    ENTER   8
    mov     %rdi, %rbx
    mov     %rsi, %rbp
    mov     %rdx, %r12
    mov     %rcx, %r13
    mov     %rbx, %rdi
    mov     %r12, %rsi
    mov     $2048, %ecx
    rep movsb
    mov     %rbx, %rdi
    lea     981b(%rip), %rsi
    lea     985b(%rip), %rdx
    call    crypto_kzg_bit_reversal
    mov     %r13, %rdi
    mov     %rdi, %rsi
    lea     971b(%rip), %rdi
    call    crypto_kzg_roots_of_unity
    mov     %rbx, %rdi
    lea     981b(%rip), %rsi
    mov     %r13, %rdx
    lea     988b(%rip), %rcx
    call    crypto_kzg_fft
    C2      crypto_kzg_fr_inverse, %rbp, 0, %r13, IP_H
    mov     %rbx, %rdi
    lea     971b(%rip), %rsi
    lea     IP_H(%r13), %rdx
    call    crypto_kzg_shift_vals
    LEAVE   8
END_FUNCTION crypto_kzg_interpolate
