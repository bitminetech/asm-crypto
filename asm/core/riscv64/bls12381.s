/*
 * BLS12-381 for RISC-V (RISC-V ELF psABI, LP64D): the field tower, the
 * groups G1 and G2, the optimal ate pairing, hash to G2 (RFC 9380) and the
 * BLS signatures of the proof of possession scheme, then the KZG commitments
 * of blobs and cells over it, as cryptography-specs v0.3.0 defines them
 * (EthLib/Cryptography/Bls and Kzg). Baseline RV64GC instructions only:
 * carries and borrows come from sltu, and big-endian bytes are read and
 * written one byte at a time.
 * Requirements: docs/reference/bls12-381.md, docs/reference/hash-to-curve.md,
 * docs/reference/bls-signatures.md, docs/reference/kzg.md,
 * docs/reference/kzg-cells.md. Layouts: include/bls12381.inc,
 * include/kzg.inc.
 *
 * The functions and their steps follow the ARM64 file one for one. The
 * pointers that ARM64 keeps in x19 to x28 are in s1 to s10. The flag
 * macros IS_ZERO and EQUAL leave their result in t0: 0 for zero or equal.
 */
.set ISA_RISCV64, 1
.include "crypto.inc"
.include "bls12381.inc"
.include "kzg.inc"
.include "platform.inc"

/* Frame of a non-leaf function: locals at sp, then ra and s0-s11. locals is a multiple of 16. */
.macro ENTER locals, save_s0=1
    addi    sp, sp, -(\locals + 112)
    UNWIND_ALLOC (\locals + 112)
    sd      ra, \locals(sp)
    UNWIND_SAVE ra, \locals
    .if \save_s0
    sd      s0, \locals+8(sp)
    UNWIND_SAVE s0, \locals+8
    .endif
    sd      s1, \locals+16(sp)
    UNWIND_SAVE s1, \locals+16
    sd      s2, \locals+24(sp)
    UNWIND_SAVE s2, \locals+24
    sd      s3, \locals+32(sp)
    UNWIND_SAVE s3, \locals+32
    sd      s4, \locals+40(sp)
    UNWIND_SAVE s4, \locals+40
    sd      s5, \locals+48(sp)
    UNWIND_SAVE s5, \locals+48
    sd      s6, \locals+56(sp)
    UNWIND_SAVE s6, \locals+56
    sd      s7, \locals+64(sp)
    UNWIND_SAVE s7, \locals+64
    sd      s8, \locals+72(sp)
    UNWIND_SAVE s8, \locals+72
    sd      s9, \locals+80(sp)
    UNWIND_SAVE s9, \locals+80
    sd      s10, \locals+88(sp)
    UNWIND_SAVE s10, \locals+88
    sd      s11, \locals+96(sp)
    UNWIND_SAVE s11, \locals+96
    UNWIND_END_PROLOGUE
.endm

.macro LEAVE locals, save_s0=1
    UNWIND_BEGIN_EPILOGUE
    ld      ra, \locals(sp)
    UNWIND_RESTORE ra
    .if \save_s0
    ld      s0, \locals+8(sp)
    UNWIND_RESTORE s0
    .endif
    ld      s1, \locals+16(sp)
    UNWIND_RESTORE s1
    ld      s2, \locals+24(sp)
    UNWIND_RESTORE s2
    ld      s3, \locals+32(sp)
    UNWIND_RESTORE s3
    ld      s4, \locals+40(sp)
    UNWIND_RESTORE s4
    ld      s5, \locals+48(sp)
    UNWIND_RESTORE s5
    ld      s6, \locals+56(sp)
    UNWIND_RESTORE s6
    ld      s7, \locals+64(sp)
    UNWIND_RESTORE s7
    ld      s8, \locals+72(sp)
    UNWIND_RESTORE s8
    ld      s9, \locals+80(sp)
    UNWIND_RESTORE s9
    ld      s10, \locals+88(sp)
    UNWIND_RESTORE s10
    ld      s11, \locals+96(sp)
    UNWIND_RESTORE s11
    addi    sp, sp, (\locals + 112)
    UNWIND_FREE (\locals + 112)
    UNWIND_END_EPILOGUE
    ret
.endm

/* ---------------------------------------------------------------- Macros */

/* rd = rs + off. Uses t6 when off is 2048 or more. */
.macro ADDR rd, rs, off
    .if (\off) < 2048
    addi    \rd, \rs, \off
    .else
    li      t6, \off
    add     \rd, \rs, t6
    .endif
.endm

/* a0 = ra + oa, a1 = rb + ob, a2 = rc + oc; then call fn. */
.macro C3 fn, ra, oa, rb, ob, rc, oc
    ADDR    a0, \ra, \oa
    ADDR    a1, \rb, \ob
    ADDR    a2, \rc, \oc
    call    \fn
.endm

.macro C2 fn, ra, oa, rb, ob
    ADDR    a0, \ra, \oa
    ADDR    a1, \rb, \ob
    call    \fn
.endm

/* The same with a global function of this library. */
.macro G3 fn, ra, oa, rb, ob, rc, oc
    ADDR    a0, \ra, \oa
    ADDR    a1, \rb, \ob
    ADDR    a2, \rc, \oc
    CALL_GLOBAL \fn
.endm

.macro G2 fn, ra, oa, rb, ob
    ADDR    a0, \ra, \oa
    ADDR    a1, \rb, \ob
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

/* Copy n bytes (a multiple of 8) from rs + os to rd + od. Uses t2 to t6. */
.macro COPY rd, od, rs, os, n
    ADDR    t4, \rs, \os
    ADDR    t5, \rd, \od
    li      t2, (\n) / 8
81: ld      t3, 0(t4)
    sd      t3, 0(t5)
    addi    t4, t4, 8
    addi    t5, t5, 8
    addi    t2, t2, -1
    bnez    t2, 81b
.endm

/* Zero n bytes (a multiple of 8) at rd + od. Uses t2, t5, t6. */
.macro ZERO rd, od, n
    ADDR    t5, \rd, \od
    li      t2, (\n) / 8
81: sd      zero, 0(t5)
    addi    t5, t5, 8
    addi    t2, t2, -1
    bnez    t2, 81b
.endm

/* t0 = 0 when the n bytes (a multiple of 8) at rs + os are all zero, else not 0. Uses t1, t2, t4, t6. */
.macro IS_ZERO rs, os, n
    ADDR    t4, \rs, \os
    li      t2, (\n) / 8
    li      t0, 0
81: ld      t1, 0(t4)
    or      t0, t0, t1
    addi    t4, t4, 8
    addi    t2, t2, -1
    bnez    t2, 81b
.endm

/* t0 = 0 when the n bytes (a multiple of 8) at ra + oa equal those at rb + ob, else not 0. Uses t1 to t6. */
.macro EQUAL ra, oa, rb, ob, n
    ADDR    t4, \ra, \oa
    ADDR    t5, \rb, \ob
    li      t2, (\n) / 8
    li      t0, 0
81: ld      t1, 0(t4)
    ld      t3, 0(t5)
    xor     t1, t1, t3
    or      t0, t0, t1
    addi    t4, t4, 8
    addi    t5, t5, 8
    addi    t2, t2, -1
    bnez    t2, 81b
.endm

/* The Fp element 1 (Montgomery form) at rd + od. Uses t2 to t6. */
.macro SET_ONE rd, od
    lla     t4, 900f
    addi    t4, t4, BLS_FP_RECORD_ONE
    ADDR    t5, \rd, \od
    li      t2, 6
81: ld      t3, 0(t4)
    sd      t3, 0(t5)
    addi    t4, t4, 8
    addi    t5, t5, 8
    addi    t2, t2, -1
    bnez    t2, 81b
.endm

/* t0 = bit n (a register) of the little-endian limbs at base (a register). */
.macro BIT base, n
    srli    t0, \n, 6
    slli    t0, t0, 3
    add     t0, \base, t0
    ld      t0, 0(t0)
    srl     t0, t0, \n
    andi    t0, t0, 1
.endm

/* d = the 8 bytes at off(base) as a big-endian number. Uses tmp. */
.macro LOAD_BE64 d, base, off, tmp
    lbu     \d, \off(\base)
    .irp k, 1, 2, 3, 4, 5, 6, 7
    slli    \d, \d, 8
    lbu     \tmp, \off+\k(\base)
    or      \d, \d, \tmp
    .endr
.endm

/* The 8 bytes at off(base) = s as a big-endian number. Uses tmp. */
.macro STORE_BE64 s, base, off, tmp
    .irp k, 0, 1, 2, 3, 4, 5, 6, 7
    srli    \tmp, \s, 56 - 8 * \k
    sb      \tmp, \off+\k(\base)
    .endr
.endm

/* d = d + s + c, with the carry out in c. Uses tmp. */
.macro ADDCARRY d, s, c, tmp
    add     \d, \d, \s
    sltu    \tmp, \d, \s
    add     \d, \d, \c
    sltu    \c, \d, \c
    or      \c, \c, \tmp
.endm

/* d = d - s - b, with the borrow out in b. Uses tmp1, tmp2. */
.macro SUBBORROW d, s, b, tmp1, tmp2
    sltu    \tmp1, \d, \s
    sub     \d, \d, \s
    sltu    \tmp2, \d, \b
    sub     \d, \d, \b
    or      \b, \tmp1, \tmp2
.endm

/* b = the borrow of x - y - b. Uses tmp1, tmp2. */
.macro BORROWOF x, y, b, tmp1, tmp2
    sltu    \tmp1, \x, \y
    sub     \tmp2, \x, \y
    sltu    \tmp2, \tmp2, \b
    or      \b, \tmp1, \tmp2
.endm

/* t0 = 0 when the bytes 1 to n - 1 at rs (8-byte aligned) are all zero, else not 0. Uses t1. */
.macro TAIL_ZERO rs, n
    lbu     t0, 1(\rs)
    lhu     t1, 2(\rs)
    or      t0, t0, t1
    lwu     t1, 4(\rs)
    or      t0, t0, t1
    .irp i, 8, 16, 24, 32, 40, 48, 56, 64, 72, 80, 88
    .if \i < \n
    ld      t1, \i(\rs)
    or      t0, t0, t1
    .endif
    .endr
.endm

/* ---------------------------------------------------------------- Fp */

/* T_j += a_j * b_i + c, with b_i in t6, c in s6; product s4 (low), s5 (high). */
.macro MAC tj, aj
    mul     s4, \aj, t6
    mulhu   s5, \aj, t6
    add     \tj, \tj, s4
    sltu    s4, \tj, s4
    add     \tj, \tj, s6
    sltu    s6, \tj, s6
    add     s6, s6, s4
    add     s6, s6, s5
.endm

/* T_j += q * p_j + c, with q in s3, p_j at off(s7), c in s6; product s4 (low), s5 (high). */
.macro MACQ tj, off
    ld      s4, \off(s7)
    mulhu   s5, s3, s4
    mul     s4, s3, s4
    add     \tj, \tj, s4
    sltu    s4, \tj, s4
    add     \tj, \tj, s6
    sltu    s6, \tj, s6
    add     s6, s6, s4
    add     s6, s6, s5
.endm

/* d_j = T_j - p_j - borrow s4, with the new borrow in s4; p_j at off(s7). Uses s5, s6, s8. */
.macro SUBP dj, tj, off
    ld      s5, \off(s7)
    sltu    s6, \tj, s5
    sub     \dj, \tj, s5
    sltu    s8, \dj, s4
    sub     \dj, \dj, s4
    or      s4, s6, s8
.endm

/* T_j = d_j when the mask s5 is all ones. Uses s6. */
.macro PICK tj, dj
    xor     s6, \dj, \tj
    and     s6, s6, s5
    xor     \tj, \tj, s6
.endm

/*
 * crypto_bls_fp_mul(result, a, b): a * b / 2^384 mod p, for a, b < p (CIOS).
 * result may be a or b. a a3 to a7 and s0, T t0 to t5 then s1 and s2, b_i
 * t6, q s3, product s4 and s5, carry s6, p record s7.
 */
LOCAL_FUNCTION crypto_bls_fp_mul
    addi    sp, sp, -80
    UNWIND_ALLOC 80
    sd      s0, 0(sp)
    UNWIND_SAVE s0, 0
    sd      s1, 8(sp)
    UNWIND_SAVE s1, 8
    sd      s2, 16(sp)
    UNWIND_SAVE s2, 16
    sd      s3, 24(sp)
    UNWIND_SAVE s3, 24
    sd      s4, 32(sp)
    UNWIND_SAVE s4, 32
    sd      s5, 40(sp)
    UNWIND_SAVE s5, 40
    sd      s6, 48(sp)
    UNWIND_SAVE s6, 48
    sd      s7, 56(sp)
    UNWIND_SAVE s7, 56
    sd      s8, 64(sp)
    UNWIND_SAVE s8, 64
    UNWIND_END_PROLOGUE
    ld      a3, 0(a1)
    ld      a4, 8(a1)
    ld      a5, 16(a1)
    ld      a6, 24(a1)
    ld      a7, 32(a1)
    ld      s0, 40(a1)
    lla     s7, 900f
    li      t0, 0
    li      t1, 0
    li      t2, 0
    li      t3, 0
    li      t4, 0
    li      t5, 0
    li      s1, 0
    .irp off, 0, 8, 16, 24, 32, 40
    ld      t6, \off(a2)                    # T += a * b_i
    li      s6, 0
    MAC     t0, a3
    MAC     t1, a4
    MAC     t2, a5
    MAC     t3, a6
    MAC     t4, a7
    MAC     t5, s0
    add     s1, s1, s6
    sltu    s2, s1, s6
    ld      s3, BLS_FP_RECORD_INVERSE(s7)
    mul     s3, t0, s3                      # q = T0 * -p^-1 mod 2^64
    li      s6, 0                           # T = (T + q * p) / 2^64
    MACQ    t0, 0
    MACQ    t1, 8
    MACQ    t2, 16
    MACQ    t3, 24
    MACQ    t4, 32
    MACQ    t5, 40
    add     s1, s1, s6
    sltu    s4, s1, s6
    add     s2, s2, s4
    mv      t0, t1
    mv      t1, t2
    mv      t2, t3
    mv      t3, t4
    mv      t4, t5
    mv      t5, s1
    mv      s1, s2
    .endr
    li      s4, 0                           # T - p when T >= p: borrow s4
    SUBP    a3, t0, 0
    SUBP    a4, t1, 8
    SUBP    a5, t2, 16
    SUBP    a6, t3, 24
    SUBP    a7, t4, 32
    SUBP    s0, t5, 40
    sltu    s5, s1, s4                      # mask s5: all ones when T >= p
    addi    s5, s5, -1
    PICK    t0, a3
    PICK    t1, a4
    PICK    t2, a5
    PICK    t3, a6
    PICK    t4, a7
    PICK    t5, s0
    sd      t0, 0(a0)
    sd      t1, 8(a0)
    sd      t2, 16(a0)
    sd      t3, 24(a0)
    sd      t4, 32(a0)
    sd      t5, 40(a0)
    UNWIND_BEGIN_EPILOGUE
    ld      s0, 0(sp)
    UNWIND_RESTORE s0
    ld      s1, 8(sp)
    UNWIND_RESTORE s1
    ld      s2, 16(sp)
    UNWIND_RESTORE s2
    ld      s3, 24(sp)
    UNWIND_RESTORE s3
    ld      s4, 32(sp)
    UNWIND_RESTORE s4
    ld      s5, 40(sp)
    UNWIND_RESTORE s5
    ld      s6, 48(sp)
    UNWIND_RESTORE s6
    ld      s7, 56(sp)
    UNWIND_RESTORE s7
    ld      s8, 64(sp)
    UNWIND_RESTORE s8
    addi    sp, sp, 80
    UNWIND_FREE 80
    UNWIND_END_EPILOGUE
    ret
END_FUNCTION crypto_bls_fp_mul

/* crypto_bls_fp_add(result, a, b): a + b mod p, for a, b < p. result may be a or b. */
LOCAL_FUNCTION crypto_bls_fp_add
    UNWIND_END_PROLOGUE
    li      t2, 0                           # the sum in a3 to a7 and t0, carry t2
    ld      a3, 0(a1)
    ld      t1, 0(a2)
    ADDCARRY a3, t1, t2, t3
    ld      a4, 8(a1)
    ld      t1, 8(a2)
    ADDCARRY a4, t1, t2, t3
    ld      a5, 16(a1)
    ld      t1, 16(a2)
    ADDCARRY a5, t1, t2, t3
    ld      a6, 24(a1)
    ld      t1, 24(a2)
    ADDCARRY a6, t1, t2, t3
    ld      a7, 32(a1)
    ld      t1, 32(a2)
    ADDCARRY a7, t1, t2, t3
    ld      t0, 40(a1)
    ld      t1, 40(a2)
    ADDCARRY t0, t1, t2, t3
    lla     a1, 900f                        # the borrow of the sum - p, in t4
    li      t4, 0
    ld      t1, 0(a1)
    BORROWOF a3, t1, t4, t3, t5
    ld      t1, 8(a1)
    BORROWOF a4, t1, t4, t3, t5
    ld      t1, 16(a1)
    BORROWOF a5, t1, t4, t3, t5
    ld      t1, 24(a1)
    BORROWOF a6, t1, t4, t3, t5
    ld      t1, 32(a1)
    BORROWOF a7, t1, t4, t3, t5
    ld      t1, 40(a1)
    BORROWOF t0, t1, t4, t3, t5
    xori    t4, t4, 1                       # mask t2: all ones on a carry or no borrow
    or      t2, t2, t4
    neg     t2, t2
    li      t4, 0                           # the sum - (p and mask)
    ld      t1, 0(a1)
    and     t1, t1, t2
    SUBBORROW a3, t1, t4, t3, t5
    ld      t1, 8(a1)
    and     t1, t1, t2
    SUBBORROW a4, t1, t4, t3, t5
    ld      t1, 16(a1)
    and     t1, t1, t2
    SUBBORROW a5, t1, t4, t3, t5
    ld      t1, 24(a1)
    and     t1, t1, t2
    SUBBORROW a6, t1, t4, t3, t5
    ld      t1, 32(a1)
    and     t1, t1, t2
    SUBBORROW a7, t1, t4, t3, t5
    ld      t1, 40(a1)
    and     t1, t1, t2
    SUBBORROW t0, t1, t4, t3, t5
    sd      a3, 0(a0)
    sd      a4, 8(a0)
    sd      a5, 16(a0)
    sd      a6, 24(a0)
    sd      a7, 32(a0)
    sd      t0, 40(a0)
    ret
END_FUNCTION crypto_bls_fp_add

/* crypto_bls_fp_sub(result, a, b): a - b mod p, for a, b < p. result may be a or b. */
LOCAL_FUNCTION crypto_bls_fp_sub
    UNWIND_END_PROLOGUE
    li      t2, 0                           # the difference in a3 to a7 and t0, borrow t2
    ld      a3, 0(a1)
    ld      t1, 0(a2)
    SUBBORROW a3, t1, t2, t3, t5
    ld      a4, 8(a1)
    ld      t1, 8(a2)
    SUBBORROW a4, t1, t2, t3, t5
    ld      a5, 16(a1)
    ld      t1, 16(a2)
    SUBBORROW a5, t1, t2, t3, t5
    ld      a6, 24(a1)
    ld      t1, 24(a2)
    SUBBORROW a6, t1, t2, t3, t5
    ld      a7, 32(a1)
    ld      t1, 32(a2)
    SUBBORROW a7, t1, t2, t3, t5
    ld      t0, 40(a1)
    ld      t1, 40(a2)
    SUBBORROW t0, t1, t2, t3, t5
    neg     t2, t2                          # all ones on a borrow
    lla     a1, 900f                        # + (p and mask)
    li      t4, 0
    ld      t1, 0(a1)
    and     t1, t1, t2
    ADDCARRY a3, t1, t4, t3
    ld      t1, 8(a1)
    and     t1, t1, t2
    ADDCARRY a4, t1, t4, t3
    ld      t1, 16(a1)
    and     t1, t1, t2
    ADDCARRY a5, t1, t4, t3
    ld      t1, 24(a1)
    and     t1, t1, t2
    ADDCARRY a6, t1, t4, t3
    ld      t1, 32(a1)
    and     t1, t1, t2
    ADDCARRY a7, t1, t4, t3
    ld      t1, 40(a1)
    and     t1, t1, t2
    ADDCARRY t0, t1, t4, t3
    sd      a3, 0(a0)
    sd      a4, 8(a0)
    sd      a5, 16(a0)
    sd      a6, 24(a0)
    sd      a7, 32(a0)
    sd      t0, 40(a0)
    ret
END_FUNCTION crypto_bls_fp_sub

    .fill 125, 2, 0x0001     # preserve preceding layout

/* Retired legacy FpPow slot; preserve layout without a callable entry. */
.set FW_ACC, 0
.set FW_TAB, 48
.set FW_SIZE, 48 + 16 * 48
    .fill 226, 2, 0x0001  /* retired FpPow slot */

/*
 * crypto_bls_fp_inverse(a, result) -> CRYPTO_OK: computes a^(p - 2) with
 * the fixed public exponent, including the zero input. The buffers are disjoint.
 */
LOCAL_FUNCTION crypto_bls_fp_inverse
    ENTER   0
    mv      a2, a1
    lla     a1, 917f
    nop
    nop
    .option push
    .option norelax
    call    crypto_bls_fp_pow
    .option pop
    li      a0, CRYPTO_OK
    LEAVE   0
END_FUNCTION crypto_bls_fp_inverse

/* Preserve the following linked function addresses. */
    .fill   825, 2, 0x0001

/*
 * crypto_bls_fp_sqrt(a, result) -> status: c = a^((p + 1) / 4) (Fp.sqrt).
 * CRYPTO_OK and c when c * c = a; CRYPTO_INVALID_ENCODING when a is not a
 * square, and nothing is written. The buffers are disjoint.
 */
.set FS_C, 0
.set FS_CC, 48
.set FS_SIZE, 96
LOCAL_FUNCTION crypto_bls_fp_sqrt
    ENTER   FS_SIZE
    mv      s1, a1
    mv      s2, a0
    mv      a0, a0
    lla     a1, 918f
    addi    a2, sp, FS_C
    call    crypto_bls_fp_pow
    C3      crypto_bls_fp_mul_standard, sp, FS_C, sp, FS_C, sp, FS_CC
    EQUAL   sp, FS_CC, s2, 0, 48
    bnez    t0, 9f
    COPY    s1, 0, sp, FS_C, 48
    li      a0, CRYPTO_OK
    LEAVE   FS_SIZE
9:  li      a0, CRYPTO_INVALID_ENCODING
    LEAVE   FS_SIZE
END_FUNCTION crypto_bls_fp_sqrt

    .p2align 4
    /* Canonical G2 infinity, in the retired parser slot. */
.Lg2_mul_infinity:
    .quad 0x760900000002FFFD, 0xEBF4000BC40C0002, 0x5F48985753C758BA, 0x77CE585370525745, 0x5C071A97A256EC6D, 0x15F65EC3FA80E493
    .zero 48
    .quad 0x760900000002FFFD, 0xEBF4000BC40C0002, 0x5F48985753C758BA, 0x77CE585370525745, 0x5C071A97A256EC6D, 0x15F65EC3FA80E493
    .zero 144
    .fill 206, 2, 0x0001


/* crypto_bls_fp_to_bytes(a, bytes): the 48 big-endian bytes of a (Fp.toBytesBE). */
LOCAL_FUNCTION crypto_bls_fp_to_bytes
    ENTER   48
    mv      s1, a1
    nop
    mv      a1, sp
    call    crypto_bls_fp_canonical
    .irp i, 0, 1, 2, 3, 4, 5
    ld      t0, 8*\i(sp)
    STORE_BE64 t0, s1, 40-8*\i, t1
    .endr
    LEAVE   48
END_FUNCTION crypto_bls_fp_to_bytes

/*
 * crypto_bls_fp_sign_bit(a, bit): the u64 1 when the value y of a satisfies
 * y > p - y (Fp.signBit), else 0.
 */
LOCAL_FUNCTION crypto_bls_fp_sign_bit
    ENTER   48
    mv      s1, a1
    mv      a1, sp
    call    crypto_bls_fp_canonical
    ld      a2, 0(sp)
    ld      a3, 8(sp)
    ld      a4, 16(sp)
    ld      a5, 24(sp)
    ld      a6, 32(sp)
    ld      a7, 40(sp)
    lla     t4, 900f                        # d = p - y, in s2 to s7
    li      t0, 0
    ld      s2, 0(t4)
    SUBBORROW s2, a2, t0, t1, t2
    ld      s3, 8(t4)
    SUBBORROW s3, a3, t0, t1, t2
    ld      s4, 16(t4)
    SUBBORROW s4, a4, t0, t1, t2
    ld      s5, 24(t4)
    SUBBORROW s5, a5, t0, t1, t2
    ld      s6, 32(t4)
    SUBBORROW s6, a6, t0, t1, t2
    ld      s7, 40(t4)
    SUBBORROW s7, a7, t0, t1, t2
    li      t0, 0                           # d - y borrows when y > d
    BORROWOF s2, a2, t0, t1, t2
    BORROWOF s3, a3, t0, t1, t2
    BORROWOF s4, a4, t0, t1, t2
    BORROWOF s5, a5, t0, t1, t2
    BORROWOF s6, a6, t0, t1, t2
    BORROWOF s7, a7, t0, t1, t2
    sd      t0, 0(s1)
    li      a0, 0
    LEAVE   48
END_FUNCTION crypto_bls_fp_sign_bit

/* ---------------------------------------------------------------- G1 */

/*
 * crypto_bls_g1_double(point, result) -> status: G1.double; disjoint buffers.
 */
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
.set GD_SIZE, 480
/* Retired private double slot; retain established downstream layout. */
.p2align 4
.fill 534, 1, 0

/*
 * crypto_bls_g1_add(first, second, point) -> status: first + second
 * (G1.add). point may be first or second.
 */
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
.set GA_SIZE, 720
FUNCTION crypto_bls_g1_add
    ENTER   GA_SIZE
    mv      s1, a0                          # first
    mv      s2, a1                          # second
    mv      s3, a2                          # point
    # Reuse dead field slots so each standard child has a disjoint output.
    C3      crypto_bls_fp_mul_standard, s1, 96, s1, 96, sp, GA_Z1Z1
    C3      crypto_bls_fp_mul_standard, s2, 96, s2, 96, sp, GA_Z2Z2
    C3      crypto_bls_fp_mul_standard, s1, 0, sp, GA_Z2Z2, sp, GA_U1
    C3      crypto_bls_fp_mul_standard, s2, 0, sp, GA_Z1Z1, sp, GA_U2
    C3      crypto_bls_fp_mul_standard, s1, 48, s2, 96, sp, GA_T
    C3      crypto_bls_fp_mul_standard, sp, GA_T, sp, GA_Z2Z2, sp, GA_S1
    C3      crypto_bls_fp_mul_standard, s2, 48, s1, 96, sp, GA_T
    C3      crypto_bls_fp_mul_standard, sp, GA_T, sp, GA_Z1Z1, sp, GA_S2
    C3      crypto_bls_fp_sub_standard, sp, GA_U2, sp, GA_U1, sp, GA_H
    C3      crypto_bls_fp_add_standard, sp, GA_H, sp, GA_H, sp, GA_T
    C3      crypto_bls_fp_mul_standard, sp, GA_T, sp, GA_T, sp, GA_I
    C3      crypto_bls_fp_mul_standard, sp, GA_H, sp, GA_I, sp, GA_J
    C3      crypto_bls_fp_sub_standard, sp, GA_S2, sp, GA_S1, sp, GA_T
    C3      crypto_bls_fp_add_standard, sp, GA_T, sp, GA_T, sp, GA_R
    C3      crypto_bls_fp_mul_standard, sp, GA_U1, sp, GA_I, sp, GA_V
    C3      crypto_bls_fp_mul_standard, sp, GA_R, sp, GA_R, sp, GA_T
    C3      crypto_bls_fp_sub_standard, sp, GA_T, sp, GA_J, sp, GA_X
    C3      crypto_bls_fp_sub_standard, sp, GA_X, sp, GA_V, sp, GA_T
    C3      crypto_bls_fp_sub_standard, sp, GA_T, sp, GA_V, sp, GA_X
    C3      crypto_bls_fp_sub_standard, sp, GA_V, sp, GA_X, sp, GA_T
    C3      crypto_bls_fp_mul_standard, sp, GA_R, sp, GA_T, sp, GA_Z
    C3      crypto_bls_fp_add_standard, sp, GA_S1, sp, GA_S1, sp, GA_T
    C3      crypto_bls_fp_mul_standard, sp, GA_T, sp, GA_J, sp, GA_I
    C3      crypto_bls_fp_sub_standard, sp, GA_Z, sp, GA_I, sp, GA_Y
    C3      crypto_bls_fp_add_standard, s1, 96, s2, 96, sp, GA_T
    C3      crypto_bls_fp_mul_standard, sp, GA_T, sp, GA_T, sp, GA_I
    C3      crypto_bls_fp_sub_standard, sp, GA_I, sp, GA_Z1Z1, sp, GA_T
    C3      crypto_bls_fp_sub_standard, sp, GA_T, sp, GA_Z2Z2, sp, GA_I
    C3      crypto_bls_fp_mul_standard, sp, GA_I, sp, GA_H, sp, GA_Z
    mv      a0, s1
    addi    a1, sp, GA_H
    call    crypto_bls_g1_double
    mv      a0, s1
    mv      a1, s2
    mv      a2, sp
    call    crypto_bls_g1_add_select
    COPY    s3, 0, sp, GA_X, 144
    li      a0, CRYPTO_OK
    LEAVE   GA_SIZE
    .fill   135, 2, 0x0001                # retain downstream symbol addresses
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
.set GB_SIZE, 624
LOCAL_FUNCTION crypto_bls_g1_add_affine
    ENTER   GB_SIZE
    mv      s1, a2                          # result
    mv      s2, a0                          # point
    mv      s3, a1                          # xy
    IS_ZERO s2, 96, 48
    bnez    t0, 1f
    COPY    s1, 0, s3, 0, 96              # point at infinity: (x, y, 1)
    SET_ONE s1, 96
    j       5f
1:  C3      crypto_bls_fp_mul_standard, s2, 96, s2, 96, sp, GB_Z1Z1
    C3      crypto_bls_fp_mul_standard, s3, 0, sp, GB_Z1Z1, sp, GB_U2
    C3      crypto_bls_fp_mul_standard, s3, 48, s2, 96, sp, GB_H
    C3      crypto_bls_fp_mul_standard, sp, GB_H, sp, GB_Z1Z1, sp, GB_S2
    EQUAL   s2, 0, sp, GB_U2, 48
    bnez    t0, 4f
    EQUAL   s2, 48, sp, GB_S2, 48
    bnez    t0, 3f
    mv      a0, s2
    mv      a1, s1
    call    crypto_bls_g1_double
    j       5f
3:  SET_ONE s1, 0                          # opposite points: infinity
    SET_ONE s1, 48
    ZERO    s1, 96, 48
    j       5f
4:  C3      crypto_bls_fp_sub_standard, sp, GB_U2, s2, 0, sp, GB_H     # h = u2 - X1
    C3      crypto_bls_fp_mul_standard, sp, GB_H, sp, GB_H, sp, GB_HH   # hh = h^2, i = 4 hh, j = h i
    C3      crypto_bls_fp_add_standard, sp, GB_HH, sp, GB_HH, sp, GB_T
    C3      crypto_bls_fp_add_standard, sp, GB_T, sp, GB_T, sp, GB_I
    C3      crypto_bls_fp_mul_standard, sp, GB_H, sp, GB_I, sp, GB_J
    C3      crypto_bls_fp_sub_standard, sp, GB_S2, s2, 48, sp, GB_T    # r = 2 (s2 - Y1)
    C3      crypto_bls_fp_add_standard, sp, GB_T, sp, GB_T, sp, GB_R
    C3      crypto_bls_fp_mul_standard, s2, 0, sp, GB_I, sp, GB_V      # v = X1 i
    C3      crypto_bls_fp_mul_standard, sp, GB_R, sp, GB_R, sp, GB_T    # X3 = r^2 - j - 2 v
    C3      crypto_bls_fp_sub_standard, sp, GB_T, sp, GB_J, sp, GB_X
    C3      crypto_bls_fp_sub_standard, sp, GB_X, sp, GB_V, sp, GB_T
    C3      crypto_bls_fp_sub_standard, sp, GB_T, sp, GB_V, sp, GB_X
    C3      crypto_bls_fp_sub_standard, sp, GB_V, sp, GB_X, sp, GB_T    # Y3 = r (v - X3) - 2 Y1 j
    C3      crypto_bls_fp_mul_standard, sp, GB_R, sp, GB_T, sp, GB_Z
    C3      crypto_bls_fp_mul_standard, s2, 48, sp, GB_J, sp, GB_T
    C3      crypto_bls_fp_add_standard, sp, GB_T, sp, GB_T, sp, GB_I
    C3      crypto_bls_fp_sub_standard, sp, GB_Z, sp, GB_I, sp, GB_Y
    C3      crypto_bls_fp_add_standard, s2, 96, sp, GB_H, sp, GB_T     # Z3 = (Z1 + h)^2 - z1z1 - hh
    C3      crypto_bls_fp_mul_standard, sp, GB_T, sp, GB_T, sp, GB_I
    C3      crypto_bls_fp_sub_standard, sp, GB_I, sp, GB_Z1Z1, sp, GB_T
    C3      crypto_bls_fp_sub_standard, sp, GB_T, sp, GB_HH, sp, GB_Z
    COPY    s1, 0, sp, GB_X, 144
5:
    li      a0, CRYPTO_OK
    LEAVE   GB_SIZE
END_FUNCTION crypto_bls_g1_add_affine

/* Preserve the linked offsets of the following routines. */
    .fill 83, 2, 0x0001      # c.nop

/* crypto_bls_g1_neg(point, negated) -> status: (X, -Y, Z) (G1.neg). */
FUNCTION crypto_bls_g1_neg
    addi    sp, sp, -112
    UNWIND_ALLOC 112
    sd      ra, 48(sp)
    UNWIND_SAVE ra, 48
    sd      s1, 56(sp)
    UNWIND_SAVE s1, 56
    sd      s2, 64(sp)
    UNWIND_SAVE s2, 64
    UNWIND_END_PROLOGUE
    mv      s1, a0
    mv      s2, a1
    COPY    s2, 0, s1, 0, 48
    COPY    s2, 96, s1, 96, 48
    COPY    sp, 0, s1, 48, 48
    C2      crypto_bls_fp_neg, sp, 0, s2, 48
    li      a0, CRYPTO_OK
    UNWIND_BEGIN_EPILOGUE
    ld      ra, 48(sp)
    UNWIND_RESTORE ra
    ld      s1, 56(sp)
    UNWIND_RESTORE s1
    ld      s2, 64(sp)
    UNWIND_RESTORE s2
    addi    sp, sp, 112
    UNWIND_FREE 112
    UNWIND_END_EPILOGUE
    ret
END_FUNCTION crypto_bls_g1_neg
    .fill 20, 2, 0x0001  # retain the following routine offsets

/* Fixed 256-round double-and-add; select the addend without a secret branch. */
.set GM_ACC, 0
.set GM_P, 144
.set GM_TMP, 288
.set GM_SIZE, 432
LOCAL_FUNCTION crypto_bls_g1_mul
    ENTER   GM_SIZE
    mv      s1, a2
    mv      s4, a0
    mv      s2, a1
    lla     s5, .Lg1_mul_infinity
    COPY    sp, GM_ACC, s5, 0, 144
    li      s3, 255
1:  C2      crypto_bls_g1_double, sp, GM_ACC, sp, GM_TMP
    COPY    sp, GM_P, s5, 0, 144
    BIT     s2, s3
    neg     t0, t0
    addi    t3, sp, GM_P
    mv      t4, s4
    li      t5, 18
2:  ld      t1, 0(t3)
    ld      t2, 0(t4)
    xor     t2, t2, t1
    and     t2, t2, t0
    xor     t1, t1, t2
    sd      t1, 0(t3)
    addi    t3, t3, 8
    addi    t4, t4, 8
    addi    t5, t5, -1
    bnez    t5, 2b
    G3      crypto_bls_g1_add, sp, GM_TMP, sp, GM_P, sp, GM_ACC
    addi    s3, s3, -1
    bgez    s3, 1b
    G3      crypto_bls_g1_add, sp, GM_ACC, s5, 0, s1, 0
    li      a0, CRYPTO_OK
    LEAVE   GM_SIZE
END_FUNCTION crypto_bls_g1_mul

/*
 * crypto_bls_g1_affine(point, xy): x = X / Z^2 and y = Y / Z^3
 * (G1.toAffine); 0 and 0 at infinity.
 */
.set GF_ZI, 0
.set GF_ZI2, 48
.set GF_ZI3, 96
.set GF_SIZE, 144
LOCAL_FUNCTION crypto_bls_g1_affine
    ENTER   GF_SIZE
    mv      s1, a1
    mv      s2, a0
    C2      crypto_bls_fp_inverse, s2, 96, sp, GF_ZI
    C3      crypto_bls_fp_mul_standard, sp, GF_ZI, sp, GF_ZI, sp, GF_ZI2
    C3      crypto_bls_fp_mul_standard, sp, GF_ZI2, sp, GF_ZI, sp, GF_ZI3
    C3      crypto_bls_fp_mul_standard, s2, 0, sp, GF_ZI2, s1, 0
    C3      crypto_bls_fp_mul_standard, s2, 48, sp, GF_ZI3, s1, 48
    li      a0, 0
    LEAVE   GF_SIZE
END_FUNCTION crypto_bls_g1_affine
/* Keep the following linked field routines at their existing addresses. */
.space 0x1e

/*
 * crypto_bls_g1_in_subgroup(point, valid): the u64 1 when r * point is the
 * point at infinity, or point is (G1.inSubgroup), else 0. For a point P of
 * E1 this holds exactly when sigma(P) = -x^2 P, with sigma(x, y) = (beta x, y)
 * (docs/reference/bls12-381.md), so it computes x^2 P = |x| (|x| P) and
 * compares: beta X Zt^2 = Xt Z^2 and Y Zt^3 = -Yt Z^3.
 */
.set GS_T, 0
.set GS_A, 144
.set GS_B, 192
.set GS_C, 240
.set GS_D, 288
.set GS_SIZE, 336
LOCAL_FUNCTION crypto_bls_g1_in_subgroup
    ENTER   GS_SIZE
    mv      s1, a0
    mv      s2, a1
    IS_ZERO s1, 96, 48
    seqz    s3, t0                          # P is infinity
    mv      a0, s1                          # t = |x| (|x| P)
    lla     a1, 926f
    addi    a2, sp, GS_A
    call    crypto_bls_g1_mul
    addi    a0, sp, GS_A
    lla     a1, 926f
    mv      a2, sp
    call    crypto_bls_g1_mul
    IS_ZERO sp, GS_T + 96, 48
    snez    s4, t0                          # t is finite
    C3      crypto_bls_fp_mul_standard, sp, GS_T + 96, sp, GS_T + 96, sp, GS_A
    C3      crypto_bls_fp_mul_standard, s1, 96, s1, 96, sp, GS_B
    mv      a0, s1
    lla     a1, 928f
    addi    a2, sp, GS_C
    call    crypto_bls_fp_mul_standard
    C3      crypto_bls_fp_mul_standard, sp, GS_C, sp, GS_A, sp, GS_D
    C3      crypto_bls_fp_mul_standard, sp, GS_T, sp, GS_B, sp, GS_C
    EQUAL   sp, GS_D, sp, GS_C, 48
    seqz    t0, t0
    and     s4, s4, t0
    C3      crypto_bls_fp_mul_standard, sp, GS_A, sp, GS_T + 96, sp, GS_C
    C3      crypto_bls_fp_mul_standard, sp, GS_B, s1, 96, sp, GS_A
    C3      crypto_bls_fp_mul_standard, s1, 48, sp, GS_C, sp, GS_B
    C3      crypto_bls_fp_mul_standard, sp, GS_T + 48, sp, GS_A, sp, GS_C
    C3      crypto_bls_fp_add_standard, sp, GS_B, sp, GS_C, sp, GS_A
    IS_ZERO sp, GS_A, 48
    seqz    t0, t0
    and     t0, t0, s4
    or      t0, t0, s3
    sd      t0, 0(s2)
    li      a0, CRYPTO_OK
    LEAVE   GS_SIZE
END_FUNCTION crypto_bls_g1_in_subgroup
    .fill 65, 2, 0x0001  /* Preserve verified child and pool placement. */

/*
 * crypto_bls_g1_uncompress(bytes, point) -> status: the point of a
 * compressed form (G1.uncompress), without the subgroup check.
 * CRYPTO_INVALID_ENCODING when the form breaks a rule or x is not the x of a
 * point; nothing is written then.
 */
.set GU_X, 0
.set GU_Y, 48
.set GU_Z, 96
.set GU_RHS, 144
.set GU_BIT, 192
.set GU_SIZE, 208
LOCAL_FUNCTION crypto_bls_g1_uncompress
    ENTER   GU_SIZE
    mv      s1, a0
    mv      s2, a1
    lbu     s3, 0(s1)
    andi    t0, s3, 0x80
    beqz    t0, 8f                          # no compression bit
    andi    t0, s3, 0x40
    beqz    t0, 2f
    li      t0, 0xC0                        # infinity: 0xC0, then zeros
    bne     s3, t0, 8f
    # The input is 8-byte aligned. Ignore the checked header byte while
    # accumulating bytes 1 through 47; keep the original instruction widths.
    .option push
    .option norvc
    lwu     t0, 0(s1)
    srli    t0, t0, 8
    lwu     t1, 4(s1)
    slli    t1, t1, 24
    or      t0, t0, t1
    .irp i, 8, 16, 24, 32, 40
    ld      t1, \i(s1)
    or      t0, t0, t1
    .endr
    .option pop
    bnez    t0, 8f
    SET_ONE s2, 0
    SET_ONE s2, 48
    ZERO    s2, 96, 48
    j       9f
2:  COPY    sp, GU_RHS, s1, 0, 48           # x with the flag bits cleared
    lbu     t0, GU_RHS(sp)
    andi    t0, t0, 0x1F
    sb      t0, GU_RHS(sp)
    C2      crypto_bls_fp_from_bytes, sp, GU_RHS, sp, GU_X
    bnez    a0, 8f
    C3      crypto_bls_fp_mul_standard, sp, GU_X, sp, GU_X, sp, GU_RHS
    C3      crypto_bls_fp_mul_standard, sp, GU_RHS, sp, GU_X, sp, GU_Y
    ADDR    a0, sp, GU_Y
    lla     a1, 923f
    ADDR    a2, sp, GU_RHS
    call    crypto_bls_fp_add_standard
    C2      crypto_bls_fp_sqrt, sp, GU_RHS, sp, GU_Y
    bnez    a0, 8f
    C2      crypto_bls_fp_sign_bit, sp, GU_Y, sp, GU_BIT
    ld      t0, GU_BIT(sp)
    srli    t1, s3, 5
    andi    t1, t1, 1
    beq     t0, t1, 3f
    COPY    sp, GU_RHS, sp, GU_Y, 48
    C2      crypto_bls_fp_neg, sp, GU_RHS, sp, GU_Y
3:  SET_ONE sp, GU_Z
    COPY    s2, 0, sp, GU_X, 144
9:  li      a0, CRYPTO_OK
    LEAVE   GU_SIZE
8:  li      a0, CRYPTO_INVALID_ENCODING
    LEAVE   GU_SIZE
END_FUNCTION crypto_bls_g1_uncompress

/*
 * crypto_bls_g1_decode(bytes, point) -> status: G1.uncompress, then the
 * subgroup check (decodeG1Export).
 */
.set GE_P, 0
.set GE_V, 144
.set GE_SIZE, 160
FUNCTION crypto_bls_g1_decode
    ENTER   GE_SIZE
    mv      s1, a0
    mv      s2, a1
    mv      a1, sp
    call    crypto_bls_g1_uncompress
    bnez    a0, 8f
    C2      crypto_bls_g1_in_subgroup, sp, GE_P, sp, GE_V
    ld      t0, GE_V(sp)
    beqz    t0, 8f
    COPY    s2, 0, sp, GE_P, 144
    li      a0, CRYPTO_OK
    LEAVE   GE_SIZE
8:  li      a0, CRYPTO_INVALID_ENCODING
    LEAVE   GE_SIZE
END_FUNCTION crypto_bls_g1_decode

/* crypto_bls_g1_compress(point, bytes) -> status: G1.compress. */
.set GC_XY, 0
.set GC_BIT, 96
.set GC_SIZE, 112
FUNCTION crypto_bls_g1_compress
    ENTER   GC_SIZE
    mv      s1, a0
    mv      s2, a1
    IS_ZERO s1, 96, 48
    seqz    s3, t0
    slli    s3, s3, 6
    addi    s3, s3, 0x80
    C2      crypto_bls_g1_affine, s1, 0, sp, GC_XY
    C2      crypto_bls_fp_to_bytes, sp, GC_XY, s2, 0
    C2      crypto_bls_fp_sign_bit, sp, GC_XY + 48, sp, GC_BIT
    ld      t0, GC_BIT(sp)
    lbu     t1, 0(s2)
    or      t1, t1, s3
    slli    t0, t0, 5
    or      t1, t1, t0
    sb      t1, 0(s2)
    li      a0, CRYPTO_OK
    LEAVE   GC_SIZE
END_FUNCTION crypto_bls_g1_compress

/* Keep the subsequent linked BLS entry addresses stable. */
.space 0x14

/* ---------------------------------------------------------------- Fp2 */

.macro F2MUL ra, oa, rb, ob, rc, oc
    C3      crypto_bls_fp2_mul, \rb, \ob, \rc, \oc, \ra, \oa
.endm

/* Use caller-owned scratch when the final destination overlaps an input. */
.macro F2MUL_TMP tmp, ra, oa, rb, ob, rc, oc
    F2MUL   sp, \tmp, \rb, \ob, \rc, \oc
    COPY    \ra, \oa, sp, \tmp, 96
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
    ENTER   0
    mv      s1, a0
    mv      s2, a1
    mv      s3, a2
    FADD    s1, 0, s2, 0, s3, 0
    FADD    s1, 48, s2, 48, s3, 48
    LEAVE   0
END_FUNCTION crypto_bls_fp2_add_compat

/* Private compatibility entry for callers still using output-first, alias-capable subtraction. */
LOCAL_FUNCTION crypto_bls_fp2_sub_compat
    ENTER   0
    mv      s1, a0
    mv      s2, a1
    mv      s3, a2
    FSUB    s1, 0, s2, 0, s3, 0
    FSUB    s1, 48, s2, 48, s3, 48
    LEAVE   0
END_FUNCTION crypto_bls_fp2_sub_compat

/* crypto_bls_fp2_neg_legacy(result, a): -a (Fp2.neg). result may be a. */
LOCAL_FUNCTION crypto_bls_fp2_neg_legacy
    ENTER   48
    mv      s1, a0
    mv      s2, a1
    COPY    sp, 0, s2, 0, 48
    C2      crypto_bls_fp_neg, sp, 0, s1, 0
    COPY    sp, 0, s2, 48, 48
    C2      crypto_bls_fp_neg, sp, 0, s1, 48
    LEAVE   48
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
.set M2_SIZE, 192
.set F2M_SIZE, 192
LOCAL_FUNCTION crypto_bls_fp2_mul
    addi    sp, sp, -(F2M_SIZE + 32)
    UNWIND_ALLOC (F2M_SIZE + 32)
    sd      ra, F2M_SIZE(sp)
    UNWIND_SAVE ra, F2M_SIZE
    sd      s1, F2M_SIZE + 8(sp)
    UNWIND_SAVE s1, F2M_SIZE + 8
    sd      s2, F2M_SIZE + 16(sp)
    UNWIND_SAVE s2, F2M_SIZE + 16
    sd      s3, F2M_SIZE + 24(sp)
    UNWIND_SAVE s3, F2M_SIZE + 24
    UNWIND_END_PROLOGUE
    mv      s2, a0
    mv      s3, a1
    mv      s1, a2
    C3      crypto_bls_fp_add_standard, s2, 0, s2, 48, sp, 0
    C3      crypto_bls_fp_add_standard, s3, 0, s3, 48, sp, 48
    C3      crypto_bls_fp_mul_standard, sp, 0, sp, 48, sp, 96
    C3      crypto_bls_fp_mul_standard, s2, 0, s3, 0, sp, 0
    C3      crypto_bls_fp_mul_standard, s2, 48, s3, 48, sp, 48
    C3      crypto_bls_fp_sub_standard, sp, 96, sp, 0, sp, 144
    C3      crypto_bls_fp_sub_standard, sp, 144, sp, 48, s1, 48
    C3      crypto_bls_fp_sub_standard, sp, 0, sp, 48, s1, 0
    li      a0, 0
    UNWIND_BEGIN_EPILOGUE
    ld      s3, F2M_SIZE + 24(sp)
    UNWIND_RESTORE s3
    ld      s2, F2M_SIZE + 16(sp)
    UNWIND_RESTORE s2
    ld      s1, F2M_SIZE + 8(sp)
    UNWIND_RESTORE s1
    ld      ra, F2M_SIZE(sp)
    UNWIND_RESTORE ra
    addi    sp, sp, (F2M_SIZE + 32)
    UNWIND_FREE (F2M_SIZE + 32)
    ret
    UNWIND_END_EPILOGUE
END_FUNCTION crypto_bls_fp2_mul
    .fill   30, 2, 0x0001

/*
 * crypto_bls_fp2_square(a, result) -> CRYPTO_OK: a^2 = ((a0 + a1)(a0 - a1), 2 a0 a1), with
 * two products in Fp. Buffers are disjoint.
 */
LOCAL_FUNCTION crypto_bls_fp2_square
    ENTER   M2_SIZE
    mv      s1, a1
    mv      s2, a0
    C3      crypto_bls_fp_add_standard, s2, 0, s2, 48, sp, M2_T0
    C3      crypto_bls_fp_sub_standard, s2, 0, s2, 48, sp, M2_T1
    C3      crypto_bls_fp_mul_standard, s2, 0, s2, 48, sp, M2_T2
    C3      crypto_bls_fp_mul_standard, sp, M2_T0, sp, M2_T1, s1, 0
    C3      crypto_bls_fp_add_standard, sp, M2_T2, sp, M2_T2, s1, 48
    LEAVE   M2_SIZE
END_FUNCTION crypto_bls_fp2_square

/* Reserved text extent preserves the linked layout of following entry points. */
    .p2align 4
    .zero   88

/* crypto_bls_fp2_mul_nr_compat(result, a): a (1 + u) = (a0 - a1, a0 + a1) (Fp2.mulByOnePlusI). result may be a. */
.set MN_T, 0
.set MN_SIZE, 48
LOCAL_FUNCTION crypto_bls_fp2_mul_nr_compat
    ENTER   MN_SIZE
    mv      s1, a0
    mv      s2, a1
    FSUB    sp, MN_T, s2, 0, s2, 48
    FADD    s1, 48, s2, 0, s2, 48
    COPY    s1, 0, sp, MN_T, 48
    LEAVE   MN_SIZE
END_FUNCTION crypto_bls_fp2_mul_nr_compat

/*
 * crypto_bls_fp2_inverse(a, result) -> CRYPTO_OK: (a0 / n, -a1 / n), n = a0^2 + a1^2
 * (Fp2.inverse); 0 gives 0. Buffers are disjoint.
 */
.set I2_N, 0
.set I2_T, 48
.set I2_SIZE, 96
LOCAL_FUNCTION crypto_bls_fp2_inverse
    addi    sp, sp, -(I2_SIZE + 32)
    UNWIND_ALLOC (I2_SIZE + 32)
    sd      ra, I2_SIZE(sp)
    UNWIND_SAVE ra, I2_SIZE
    sd      s1, I2_SIZE+8(sp)
    UNWIND_SAVE s1, I2_SIZE+8
    sd      s2, I2_SIZE+16(sp)
    UNWIND_SAVE s2, I2_SIZE+16
    UNWIND_END_PROLOGUE
    mv      s1, a1
    mv      s2, a0
    C3      crypto_bls_fp_mul_standard, s2, 0, s2, 0, sp, I2_N
    C3      crypto_bls_fp_mul_standard, s2, 48, s2, 48, sp, I2_T
    C3      crypto_bls_fp_add_standard, sp, I2_N, sp, I2_T, s1, 0
    C2      crypto_bls_fp_inverse, s1, 0, sp, I2_N
    C3      crypto_bls_fp_mul_standard, s2, 0, sp, I2_N, s1, 0
    C3      crypto_bls_fp_mul_standard, s2, 48, sp, I2_N, sp, I2_T
    C2      crypto_bls_fp_neg, sp, I2_T, s1, 48
    li      a0, CRYPTO_OK
    UNWIND_BEGIN_EPILOGUE
    ld      ra, I2_SIZE(sp)
    UNWIND_RESTORE ra
    ld      s1, I2_SIZE+8(sp)
    UNWIND_RESTORE s1
    ld      s2, I2_SIZE+16(sp)
    UNWIND_RESTORE s2
    addi    sp, sp, I2_SIZE + 32
    UNWIND_FREE (I2_SIZE + 32)
    UNWIND_END_EPILOGUE
    ret
END_FUNCTION crypto_bls_fp2_inverse

/* Preserve the following linked function addresses. */
    .fill   19, 2, 0x0001

/*
 * crypto_bls_fp2_sqrt(a, result) -> status: exact EthLib complex-method root.
 * Only the final returned status controls whether the result is written.
 * Real-input selection and the root orientation use value selection.
 * The input and output are disjoint.
 */
.macro Q2_EQUAL lo, hi
    ADDR    a1, sp, \lo
    ADDR    a2, sp, \hi
    li      a3, 6
    li      a5, 0
81: ld      a4, 0(a1)
    ld      a0, 0(a2)
    xor     a4, a4, a0
    or      a5, a5, a4
    addi    a1, a1, 8
    addi    a2, a2, 8
    addi    a3, a3, -1
    bnez    a3, 81b
.endm

.set Q2_S, 0
.set Q2_T, 48
.set Q2_C0, 96
.set Q2_C1, 144
.set Q2_SIZE, 192
LOCAL_FUNCTION crypto_bls_fp2_sqrt
    ENTER   Q2_SIZE
    mv      s1, a1                          # pending output
    mv      s2, a0                          # input
    lla     s5, 918f
    C3      crypto_bls_fp_mul_standard, s2, 0, s2, 0, sp, Q2_C0          # norm
    C3      crypto_bls_fp_mul_standard, s2, 48, s2, 48, sp, Q2_S
    C3      crypto_bls_fp_add_standard, sp, Q2_C0, sp, Q2_S, sp, Q2_T
    C3      crypto_bls_fp_pow, sp, Q2_T, s5, 0, sp, Q2_S
    C3      crypto_bls_fp_mul_standard, sp, Q2_S, sp, Q2_S, sp, Q2_C0
    Q2_EQUAL Q2_C0, Q2_T
    seqz    s3, a5                          # norm is a square
    C3      crypto_bls_fp_add_standard, s2, 0, sp, Q2_S, sp, Q2_C0
    lla     a1, 903f
    ADDR    a0, sp, Q2_C0
    ADDR    a2, sp, Q2_T
    call    crypto_bls_fp_mul_standard
    IS_ZERO s2, 48, 48
    seqz    a5, t0
    neg     a5, a5                          # mask for real inputs
    addi    a1, sp, Q2_T
    mv      a2, s2
    li      a3, 6
5:  ld      a4, 0(a1)
    ld      a0, 0(a2)
    xor     a0, a0, a4
    and     a0, a0, a5
    xor     a4, a4, a0
    sd      a4, 0(a1)
    addi    a1, a1, 8
    addi    a2, a2, 8
    addi    a3, a3, -1
    bnez    a3, 5b
    C3      crypto_bls_fp_pow, sp, Q2_T, s5, 0, sp, Q2_C0
    C3      crypto_bls_fp_mul_standard, sp, Q2_C0, sp, Q2_C0, sp, Q2_S
    Q2_EQUAL Q2_S, Q2_T
    snez    s0, a5                          # swap if c² != delta
    neg     s0, s0
    C3      crypto_bls_fp_add_standard, sp, Q2_C0, sp, Q2_C0, sp, Q2_T
    C2      crypto_bls_fp_inverse, sp, Q2_T, sp, Q2_S
    C3      crypto_bls_fp_mul_standard, s2, 48, sp, Q2_S, sp, Q2_C1
    beqz    s3, 8f                          # public return status
    addi    a1, sp, Q2_C0
    mv      a2, s1
    li      a3, 6
6:  ld      a4, 0(a1)
    ld      a5, 48(a1)
    mv      a0, a4
    xor     a0, a0, a5
    and     a0, a0, s0
    xor     a4, a4, a0
    xor     a5, a5, a0
    sd      a4, 0(a2)
    sd      a5, 48(a2)
    addi    a1, a1, 8
    addi    a2, a2, 8
    addi    a3, a3, -1
    bnez    a3, 6b
    li      a0, CRYPTO_OK
    j       9f
8:  li      a0, CRYPTO_INVALID_ENCODING
9:  LEAVE   Q2_SIZE
    /* Keep following linked addresses after RV64 call relaxation. */
    .fill 3, 2, 0x0001
END_FUNCTION crypto_bls_fp2_sqrt

/*
 * crypto_bls_fp2_sign_bit(a, bit): Fp2.signBit: the sign bit of c1 when c1
 * is not 0, else that of c0, as the u64 1 or 0.
 */
LOCAL_FUNCTION crypto_bls_fp2_sign_bit
    ENTER   16
    mv      s1, a1
    mv      s2, a0
    C2      crypto_bls_fp_sign_bit, s2, 0, sp, 0
    C2      crypto_bls_fp_sign_bit, s2, 48, sp, 8
    IS_ZERO s2, 48, 48
    sltu    t0, zero, t0
    addi    t0, t0, -1
    ld      t1, 0(sp)
    ld      t2, 8(sp)
    xor     t1, t1, t2
    and     t1, t1, t0
    xor     t2, t2, t1
    sd      t2, 0(s1)
    li      a0, CRYPTO_OK
    LEAVE   16
    /* Preserve the linked addresses of the following routines. */
    c.nop
    c.nop
    c.nop
END_FUNCTION crypto_bls_fp2_sign_bit

/* ---------------------------------------------------------------- G2 */

/* crypto_bls_g2_double(point, result): 2 * point (G2.double). */
/* Rotate five work slots so each Fp2 call has a disjoint output. */
.set HD_C, 0
.set HD_X, 96
.set HD_Y, 192
.set HD_Z, 288
.set HD_T, 384
.set HD_SIZE, 480
LOCAL_FUNCTION crypto_bls_g2_double
    addi    sp, sp, -(HD_SIZE + 32)
    UNWIND_ALLOC (HD_SIZE + 32)
    sd      ra, HD_SIZE(sp)
    UNWIND_SAVE ra, HD_SIZE
    sd      s1, HD_SIZE+8(sp)
    UNWIND_SAVE s1, HD_SIZE+8
    sd      s2, HD_SIZE+16(sp)
    UNWIND_SAVE s2, HD_SIZE+16
    UNWIND_END_PROLOGUE
    mv      s1, a1
    mv      s2, a0
    C2      crypto_bls_fp2_square, s2, 0, sp, HD_C
    C2      crypto_bls_fp2_square, s2, 96, sp, HD_X
    C2      crypto_bls_fp2_square, sp, HD_X, sp, HD_Y
    C3      crypto_bls_fp2_add, s2, 0, sp, HD_X, sp, HD_Z
    C2      crypto_bls_fp2_square, sp, HD_Z, sp, HD_X
    C3      crypto_bls_fp2_sub, sp, HD_X, sp, HD_C, sp, HD_Z
    C3      crypto_bls_fp2_sub, sp, HD_Z, sp, HD_Y, sp, HD_X
    C3      crypto_bls_fp2_add, sp, HD_X, sp, HD_X, sp, HD_Z
    C3      crypto_bls_fp2_add, sp, HD_C, sp, HD_C, sp, HD_X
    C3      crypto_bls_fp2_add, sp, HD_X, sp, HD_C, sp, HD_T
    C2      crypto_bls_fp2_square, sp, HD_T, sp, HD_X
    C3      crypto_bls_fp2_sub, sp, HD_X, sp, HD_Z, sp, HD_C
    C3      crypto_bls_fp2_sub, sp, HD_C, sp, HD_Z, sp, HD_X
    C3      crypto_bls_fp2_sub, sp, HD_Z, sp, HD_X, sp, HD_C
    C3      crypto_bls_fp2_mul, sp, HD_T, sp, HD_C, sp, HD_Z
    C3      crypto_bls_fp2_add, sp, HD_Y, sp, HD_Y, sp, HD_C
    C3      crypto_bls_fp2_add, sp, HD_C, sp, HD_C, sp, HD_Y
    C3      crypto_bls_fp2_add, sp, HD_Y, sp, HD_Y, sp, HD_C
    C3      crypto_bls_fp2_sub, sp, HD_Z, sp, HD_C, sp, HD_Y
    C3      crypto_bls_fp2_add, s2, 96, s2, 96, sp, HD_C
    C3      crypto_bls_fp2_mul, sp, HD_C, s2, 192, sp, HD_Z
    # Both cases read the same coordinates and make the same stores.
    IS_ZERO s2, 192, 96
    snez    t0, t0
    neg     t0, t0
    mv      t4, s2
    mv      t5, s1
    addi    t6, sp, HD_X
    li      t2, 36
1:  ld      t1, 0(t4)
    ld      t3, 0(t6)
    xor     t3, t3, t1
    and     t3, t3, t0
    xor     t1, t1, t3
    sd      t1, 0(t5)
    addi    t4, t4, 8
    addi    t5, t5, 8
    addi    t6, t6, 8
    addi    t2, t2, -1
    bnez    t2, 1b
    li      a0, CRYPTO_OK
    UNWIND_BEGIN_EPILOGUE
    ld      s2, HD_SIZE+16(sp)
    UNWIND_RESTORE s2
    ld      s1, HD_SIZE+8(sp)
    UNWIND_RESTORE s1
    ld      ra, HD_SIZE(sp)
    UNWIND_RESTORE ra
    addi    sp, sp, (HD_SIZE + 32)
    UNWIND_FREE (HD_SIZE + 32)
    ret
    UNWIND_END_EPILOGUE
    # Preserve the surrounding symbols' linked positions.
    .fill   76, 2, 0x0001
END_FUNCTION crypto_bls_g2_double

/*
 * crypto_bls_g2_add(first, second, result) -> CRYPTO_OK.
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
.set HA_SIZE, 1056
LOCAL_FUNCTION crypto_bls_g2_add
    ENTER   HA_SIZE
    mv      s1, a0
    mv      s2, a1
    mv      s3, a2
    F2SQR   sp, HA_Z1Z1, s1, 192
    F2SQR   sp, HA_Z2Z2, s2, 192
    F2MUL   sp, HA_U1, s1, 0, sp, HA_Z2Z2
    F2MUL   sp, HA_U2, s2, 0, sp, HA_Z1Z1
    F2MUL   sp, HA_X, s1, 96, s2, 192
    F2MUL   sp, HA_S1, sp, HA_X, sp, HA_Z2Z2
    F2MUL   sp, HA_Y, s2, 96, s1, 192
    F2MUL   sp, HA_S2, sp, HA_Y, sp, HA_Z1Z1
    EQUAL   sp, HA_U1, sp, HA_U2, 96
    seqz    s4, t0
    neg     s4, s4
    EQUAL   sp, HA_S1, sp, HA_S2, 96
    seqz    s5, t0
    neg     s5, s5
    C3      crypto_bls_fp2_sub, sp, HA_U2, sp, HA_U1, sp, HA_I
    C3      crypto_bls_fp2_add, sp, HA_I, sp, HA_I, sp, HA_U2
    F2SQR   sp, HA_X, sp, HA_U2
    C3      crypto_bls_fp2_mul, sp, HA_I, sp, HA_X, sp, HA_J
    C3      crypto_bls_fp2_sub, sp, HA_S2, sp, HA_S1, sp, HA_U2
    C3      crypto_bls_fp2_add, sp, HA_U2, sp, HA_U2, sp, HA_S2
    C3      crypto_bls_fp2_mul, sp, HA_U1, sp, HA_X, sp, HA_Y
    F2SQR   sp, HA_U1, sp, HA_S2
    C3      crypto_bls_fp2_sub, sp, HA_U1, sp, HA_J, sp, HA_X
    C3      crypto_bls_fp2_sub, sp, HA_X, sp, HA_Y, sp, HA_U1
    C3      crypto_bls_fp2_sub, sp, HA_U1, sp, HA_Y, sp, HA_X
    C3      crypto_bls_fp2_sub, sp, HA_Y, sp, HA_X, sp, HA_U2
    C3      crypto_bls_fp2_mul, sp, HA_S2, sp, HA_U2, sp, HA_U1
    C3      crypto_bls_fp2_add, sp, HA_S1, sp, HA_S1, sp, HA_U2
    C3      crypto_bls_fp2_mul, sp, HA_U2, sp, HA_J, sp, HA_S2
    C3      crypto_bls_fp2_sub, sp, HA_U1, sp, HA_S2, sp, HA_Y
    C3      crypto_bls_fp2_add, s1, 192, s2, 192, sp, HA_J
    F2SQR   sp, HA_U2, sp, HA_J
    C3      crypto_bls_fp2_sub, sp, HA_U2, sp, HA_Z1Z1, sp, HA_U1
    C3      crypto_bls_fp2_sub, sp, HA_U1, sp, HA_Z2Z2, sp, HA_U2
    C3      crypto_bls_fp2_mul, sp, HA_U2, sp, HA_I, sp, HA_Z
    C2      crypto_bls_g2_double, s1, 0, sp, 0
    IS_ZERO s1, 192, 96
    seqz    s6, t0
    neg     s6, s6
    IS_ZERO s2, 192, 96
    seqz    s7, t0
    neg     s7, s7
    not     s4, s4
    addi    s8, sp, 288
    ZERO    s8, 0, 288
    lla     a4, 900f
    addi    a4, a4, BLS_FP_RECORD_ONE
    mv      a5, s8
    li      a2, 6
82: ld      a3, 0(a4)
    sd      a3, 0(a5)
    sd      a3, 96(a5)
    addi    a4, a4, 8
    addi    a5, a5, 8
    addi    a2, a2, -1
    bnez    a2, 82b
    mv      a0, s5
    mv      a1, s4
    mv      a4, s7
    mv      a5, s6
    addi    t3, sp, HA_X
    mv      t4, sp
    li      t5, 36
81: ld      a2, 0(s8)
    ld      a3, 0(t4)
    xor     a3, a3, a2
    and     a3, a3, a0
    xor     a2, a2, a3
    ld      a3, 0(t3)
    xor     a3, a3, a2
    and     a3, a3, a1
    xor     a2, a2, a3
    ld      a3, 0(s1)
    xor     a3, a3, a2
    and     a3, a3, a4
    xor     a2, a2, a3
    ld      a3, 0(s2)
    xor     a3, a3, a2
    and     a3, a3, a5
    xor     a2, a2, a3
    sd      a2, 0(s3)
    addi    s8, s8, 8
    addi    t4, t4, 8
    addi    t3, t3, 8
    addi    s1, s1, 8
    addi    s2, s2, 8
    addi    s3, s3, 8
    addi    t5, t5, -1
    bnez    t5, 81b
    li      a0, 0
    LEAVE   HA_SIZE
END_FUNCTION crypto_bls_g2_add

    /* Retain the linked layout of subsequent routines and constants. */
    .fill 19, 2, 0x0001

/* crypto_bls_g2_neg(point, result) -> status: (X, -Y, Z) (G2.neg), with disjoint points. */
LOCAL_FUNCTION crypto_bls_g2_neg
    ENTER   0
    mv      s1, a1
    mv      s2, a0
    COPY    s1, 0, s2, 0, 96
    COPY    s1, 192, s2, 192, 96
    C2      crypto_bls_fp2_neg, s2, 96, s1, 96
    LEAVE   0
END_FUNCTION crypto_bls_g2_neg

/*
 * crypto_bls_g2_mul(point, scalar, result) -> status.
 * Run 256 double-and-add rounds, selecting the addend without branching
 * on the scalar. Use the output as the temporary for the doubled point.
 * The last addition canonicalizes the point at infinity.
 */
.set HM_ACC, 0
.set HM_P, 288
.set HM_SIZE, 576
LOCAL_FUNCTION crypto_bls_g2_mul
    ENTER   HM_SIZE
    mv      s1, a2
    mv      s4, a0
    mv      s2, a1
    lla     s5, .Lg2_mul_infinity
    COPY    sp, HM_ACC, s5, 0, 288
    li      s3, 255
1:  C2      crypto_bls_g2_double, sp, HM_ACC, s1, 0
    COPY    sp, HM_P, s5, 0, 288
    BIT     s2, s3
    neg     t0, t0
    addi    t3, sp, HM_P
    mv      t4, s4
    li      t5, 36
2:  ld      t1, 0(t3)
    ld      t2, 0(t4)
    xor     t2, t2, t1
    and     t2, t2, t0
    xor     t1, t1, t2
    sd      t1, 0(t3)
    addi    t3, t3, 8
    addi    t4, t4, 8
    addi    t5, t5, -1
    bnez    t5, 2b
    C3      crypto_bls_g2_add, s1, 0, sp, HM_P, sp, HM_ACC
    addi    s3, s3, -1
    bgez    s3, 1b
    C3      crypto_bls_g2_add, sp, HM_ACC, s5, 0, s1, 0
    li      a0, CRYPTO_OK
    LEAVE   HM_SIZE
END_FUNCTION crypto_bls_g2_mul
    /* Preserve the offsets of the linked field routines. */
    .fill 53, 2, 0x0001

/* crypto_bls_g2_affine(point, xy): x = X / Z^2, y = Y / Z^3 (G2.toAffine); 0 and 0 at infinity. */
.set HF_ZI, 0
.set HF_ZI2, 96
.set HF_ZI3, 192
.set HF_SIZE, 288
LOCAL_FUNCTION crypto_bls_g2_affine
    ENTER   HF_SIZE
    mv      s1, a1
    mv      s2, a0
    C2      crypto_bls_fp2_inverse, s2, 192, sp, HF_ZI
    F2SQR   sp, HF_ZI2, sp, HF_ZI
    F2MUL   sp, HF_ZI3, sp, HF_ZI2, sp, HF_ZI
    F2MUL_TMP HF_ZI, s1, 0, s2, 0, sp, HF_ZI2
    F2MUL_TMP HF_ZI, s1, 96, s2, 96, sp, HF_ZI3
    li      a0, 0
    LEAVE   HF_SIZE
END_FUNCTION crypto_bls_g2_affine
/* Preserve the layout of the independently checked linked routines after this function. */
    .space  0x18

/*
 * crypto_bls_g2_in_subgroup(point, valid) -> status. For a point P of E2
 * the subgroup test is psi(P) + [|x|]P = O. Keep the positive multiple
 * and reuse the signed multiple's slot for psi(P). Test all 12 limbs of Z.
 */
LOCAL_FUNCTION crypto_bls_g2_in_subgroup
    addi    sp, sp, -624
    UNWIND_ALLOC 624
    sd      ra, 576(sp)
    UNWIND_SAVE ra, 576
    sd      s1, 584(sp)
    UNWIND_SAVE s1, 584
    sd      s2, 592(sp)
    UNWIND_SAVE s2, 592
    sd      s3, 600(sp)
    UNWIND_SAVE s3, 600
    sd      s4, 608(sp)
    UNWIND_SAVE s4, 608
    UNWIND_END_PROLOGUE
    mv      s4, a1
    addi    s1, sp, -288
    mv      s2, a0
    mv      s3, sp
    C3      crypto_bls_g2_mul_neg_x, s2, 0, s3, 0, s3, 288
    /* The signed product no longer owns the space for the sum. */
    addi    sp, sp, -288
    UNWIND_ALLOC 288
    C2      crypto_bls_psi, s2, 0, s3, 288
    C3      crypto_bls_g2_add, s3, 288, s3, 0, s1, 0
    li      t0, 0
    .irp    off, 192,200,208,216,224,232,240,248,256,264,272,280
    ld      t1, \off(s1)
    or      t0, t0, t1
    .endr
    seqz    t0, t0
    sd      t0, 0(s4)
    li      a0, 0
    UNWIND_BEGIN_EPILOGUE
    ld      ra, 864(sp)
    UNWIND_RESTORE ra
    ld      s1, 872(sp)
    UNWIND_RESTORE s1
    ld      s2, 880(sp)
    UNWIND_RESTORE s2
    ld      s3, 888(sp)
    UNWIND_RESTORE s3
    ld      s4, 896(sp)
    UNWIND_RESTORE s4
    addi    sp, sp, 912
    UNWIND_FREE 912
    ret
    UNWIND_END_EPILOGUE
END_FUNCTION crypto_bls_g2_in_subgroup
    /* Keep the following linked entries fixed outside the subgroup body. */
    .fill   87, 4, 0x00000013
    .2byte  0x0001

/*
 * crypto_bls_g2_uncompress(bytes, point) -> status: the point of a
 * compressed form (G2.uncompress), without the subgroup check.
 * CRYPTO_INVALID_ENCODING when the form breaks a rule or x is not the x of a
 * point; nothing is written then.
 */
.set HU_X, 0
.set HU_Y, 96
.set HU_Z, 192
.set HU_RHS, 288
.set HU_BIT, 384
.set HU_SIZE, 400
LOCAL_FUNCTION crypto_bls_g2_uncompress
    ENTER   HU_SIZE
    mv      s1, a0
    mv      s2, a1
    lbu     s3, 0(s1)
    andi    t0, s3, 0x80
    beqz    t0, 8f
    andi    t0, s3, 0x40
    beqz    t0, 2f
    li      t0, 0xC0                        # infinity: 0xC0, then 95 zero bytes
    bne     s3, t0, 8f
    # The input is 8-byte aligned. Ignore the checked header byte while
    # accumulating bytes 1 through 95 with aligned word and doubleword loads.
    .option push
    .option norvc
    lwu     t0, 0(s1)
    srli    t0, t0, 8
    lwu     t1, 4(s1)
    slli    t1, t1, 24
    or      t0, t0, t1
    .irp i, 8, 16, 24, 32, 40, 48, 56, 64, 72, 80, 88
    ld      t1, \i(s1)
    or      t0, t0, t1
    .endr
    .option pop
    bnez    t0, 8f
    SET_ONE s2, 0
    ZERO    s2, 48, 48
    SET_ONE s2, 96
    ZERO    s2, 144, 144
    j       9f
2:  COPY    sp, HU_RHS, s1, 0, 96           # x1 with the flag bits cleared, then x0
    lbu     t0, HU_RHS(sp)
    andi    t0, t0, 0x1F
    sb      t0, HU_RHS(sp)
    C2      crypto_bls_fp_from_bytes, sp, HU_RHS, sp, HU_X + 48
    bnez    a0, 8f
    C2      crypto_bls_fp_from_bytes, sp, HU_RHS + 48, sp, HU_X
    bnez    a0, 8f
    F2SQR   sp, HU_Z, sp, HU_X  # x^3 + 4 (1 + u)
    F2MUL   sp, HU_RHS, sp, HU_Z, sp, HU_X
    ADDR    a0, sp, HU_RHS
    lla     a1, 901f
    ADDR    a2, sp, HU_Z
    call    crypto_bls_fp2_add
    C2      crypto_bls_fp2_sqrt, sp, HU_Z, sp, HU_Y
    bnez    a0, 8f
    C2      crypto_bls_fp2_sign_bit, sp, HU_Y, sp, HU_BIT
    /* All rejection paths are complete. Keep the root on the stack so that
       negation reads and writes disjoint regions. */
    SET_ONE sp, HU_Z
    ZERO    sp, HU_Z + 48, 48
    COPY    s2, 0, sp, HU_X, 288
    ld      t0, HU_BIT(sp)
    srli    a1, s3, 5
    andi    a1, a1, 1
    beq     t0, a1, 9f
    C2      crypto_bls_fp2_neg, sp, HU_Y, s2, HU_Y
9:  li      a0, CRYPTO_OK
    LEAVE   HU_SIZE
8:  li      a0, CRYPTO_INVALID_ENCODING
    LEAVE   HU_SIZE
END_FUNCTION crypto_bls_g2_uncompress

/* crypto_bls_g2_decode(bytes, point) -> status: G2.uncompress, then the subgroup check (decodeG2Export). */
.set HE_P, 0
.set HE_V, 288
.set HE_SIZE, 304
FUNCTION crypto_bls_g2_decode
    ENTER   HE_SIZE
    mv      s1, a0
    mv      s2, a1
    mv      a1, sp
    call    crypto_bls_g2_uncompress
    bnez    a0, 8f
    C2      crypto_bls_g2_in_subgroup, sp, HE_P, sp, HE_V
    ld      t0, HE_V(sp)
    beqz    t0, 8f
    COPY    s2, 0, sp, HE_P, 288
    li      a0, CRYPTO_OK
    LEAVE   HE_SIZE
8:  li      a0, CRYPTO_INVALID_ENCODING
    LEAVE   HE_SIZE
END_FUNCTION crypto_bls_g2_decode

/* crypto_bls_g2_compress(point, bytes) -> status: G2.compress. */
.set HC_XY, 0
.set HC_BIT, 192
.set HC_SIZE, 208
FUNCTION crypto_bls_g2_compress
    ENTER   HC_SIZE
    mv      s1, a0
    mv      s2, a1
    IS_ZERO s1, 192, 96
    seqz    s3, t0
    slli    s3, s3, 6
    addi    s3, s3, 0x80
    C2      crypto_bls_g2_affine, s1, 0, sp, HC_XY
    C2      crypto_bls_fp_to_bytes, sp, HC_XY + 48, s2, 0 # c1
    C2      crypto_bls_fp_to_bytes, sp, HC_XY, s2, 48 # c0
    C2      crypto_bls_fp2_sign_bit, sp, HC_XY + 96, sp, HC_BIT
    ld      t0, HC_BIT(sp)
    lbu     t1, 0(s2)
    or      t1, t1, s3
    slli    t0, t0, 5
    or      t1, t1, t0
    sb      t1, 0(s2)
    li      a0, CRYPTO_OK
    LEAVE   HC_SIZE
END_FUNCTION crypto_bls_g2_compress

/* Keep the subsequent linked BLS entry addresses stable. */
.space 0x14

/* ---------------------------------------------------------------- Hash to G2 (HashToCurve.lean) */

/* Copy the bytes [rs, rs + rn) to rd; rd and rs end past the bytes, rn ends at 0. Uses t0. */
.macro COPYB rd, rs, rn
    beqz    \rn, 82f
81: lbu     t0, 0(\rs)
    sb      t0, 0(\rd)
    addi    \rs, \rs, 1
    addi    \rd, \rd, 1
    addi    \rn, \rn, -1
    bnez    \rn, 81b
82:
.endm

/*
 * crypto_bls_xmd(message, dst, length, work, uniform): the first length
 * bytes of expand_message_xmd (expandMessageXmd), for length at most 8160,
 * written as a ByteList. Sized work holds at least 368 + max(323 + count of
 * message, 17 + count of dst) bytes.
 */
.set XW_B0, 0
.set XW_BI, 32
.set XW_DSTP, 64
.set XW_DPLEN, 328
.set XW_BUF, 336
.set XW_DATA, 360
/* SHA-256 of the nreg bytes of the BUF data of work s4, digest at s4 + dig. Uses t5. */
.macro XHASH nreg, dig
    ADDR    a0, s4, XW_BUF
    addi    t5, \nreg, 24
    sd      t5, 0(a0)                       # size
    li      t5, 24
    sd      t5, 8(a0)                       # offset
    sd      \nreg, 16(a0)                   # count
    ADDR    a1, s4, \dig
    CALL_GLOBAL crypto_sha256
.endm

LOCAL_FUNCTION crypto_bls_xmd
    ENTER   0
    mv      s1, a0                          # message
    ld      s3, 0(a2)                       # length
    addi    s4, a3, 8                       # skip work size
    addi    s5, a4, CRYPTO_BYTES_FIXED
    li      t0, CRYPTO_BYTES_FIXED
    sd      t0, CRYPTO_BYTES_OFFSET(a4)
    sd      s3, CRYPTO_BYTES_COUNT(a4)
    ld      s6, 8(a1)
    ld      s7, 16(a1)
    add     s6, a1, s6
    ADDR    s8, s4, XW_DATA
    li      t0, 255
    bleu    s7, t0, 1f
    lla     t0, 930f                        # a long DST: SHA-256("H2C-OVERSIZE-DST-" || DST)
    ld      t1, 0(t0)
    sd      t1, 0(s8)
    ld      t1, 8(t0)
    sd      t1, 8(s8)
    lbu     t1, 16(t0)
    sb      t1, 16(s8)
    addi    t1, s8, 17
    mv      t3, s7
    COPYB   t1, s6, t3
    addi    t4, s7, 17
    XHASH   t4, XW_DSTP
    li      s7, 32
    j       2f
1:  addi    t1, s4, XW_DSTP
    mv      t3, s7
    COPYB   t1, s6, t3
2:  addi    t0, s4, XW_DSTP                 # DST' = DST || I2OSP(len(DST), 1)
    add     t0, t0, s7
    sb      s7, 0(t0)
    ADDR    s7, s7, 1
    sd      s7, XW_DPLEN(s4)
    /* b_0 = H(Z_pad || msg || I2OSP(length, 2) || I2OSP(0, 1) || DST') */
    ZERO    s8, 0, 64
    addi    t1, s8, 64
    ld      t2, 8(s1)
    ld      t3, 16(s1)
    add     t2, s1, t2
    COPYB   t1, t2, t3
    srli    t0, s3, 8
    sb      t0, 0(t1)
    sb      s3, 1(t1)
    sb      zero, 2(t1)
    addi    t1, t1, 3
    addi    t2, s4, XW_DSTP
    ld      t3, XW_DPLEN(s4)
    COPYB   t1, t2, t3
    sub     t4, t1, s8
    XHASH   t4, XW_B0
    /* b_1 = H(b_0 || I2OSP(1, 1) || DST'); b_i = H((b_0 xor b_(i-1)) || I2OSP(i, 1) || DST') */
    COPY    s4, XW_DATA, s4, XW_B0, 32
    li      s9, 1                           # i
    li      s10, 0                          # bytes written
3:  addi    t1, s8, 32
    sb      s9, 0(t1)
    addi    t1, t1, 1
    addi    t2, s4, XW_DSTP
    ld      t3, XW_DPLEN(s4)
    COPYB   t1, t2, t3
    sub     t4, t1, s8
    XHASH   t4, XW_BI
    sub     t3, s3, s10                     # copy min(32, length - written) bytes
    li      t0, 32
    bltu    t3, t0, 5f
    mv      t3, t0
5:  add     t1, s5, s10
    addi    t2, s4, XW_BI
    add     s10, s10, t3
    COPYB   t1, t2, t3
    bgeu    s10, s3, 9f
    ADDR    s9, s9, 1
    .irp off, 0, 8, 16, 24
    ld      t0, XW_B0 + \off(s4)
    ld      t1, XW_BI + \off(s4)
    xor     t0, t0, t1
    sd      t0, \off(s8)
    .endr
    j       3b
9:  li      a0, CRYPTO_OK
    LEAVE   0
END_FUNCTION crypto_bls_xmd

/*
 * crypto_bls_fp_from_bytes64(bytes, result) -> CRYPTO_OK: the 64 big-endian bytes, a
 * number n below 2^512, as n mod p in Montgomery form (fpFromBytesL).
 * n = hi 2^384 + lo: result = lo * R^2 / R + hi * R^3 / R, with R = 2^384.
 */
.set F64_LO, 0
.set F64_HI, 48
.set F64_A, 96
.set F64_SIZE, 144
LOCAL_FUNCTION crypto_bls_fp_from_bytes64
    ENTER   F64_SIZE
    mv      s1, a1
    mv      s2, a0
    .irp i, 0, 1, 2, 3, 4, 5
    LOAD_BE64 t0, s2, 56-8*\i, t1           # lo: bytes 16 to 63, least significant last
    sd      t0, F64_LO+8*\i(sp)
    .endr
    LOAD_BE64 t0, s2, 8, t1                 # hi: bytes 0 to 15
    sd      t0, F64_HI(sp)
    LOAD_BE64 t0, s2, 0, t1
    sd      t0, F64_HI+8(sp)
    ZERO    sp, F64_HI + 16, 32
    lla     a1, 900f
    ADDR    a1, a1, BLS_FP_RECORD_R2
    ADDR    a2, sp, F64_A
    ADDR    a0, sp, F64_LO
    call    crypto_bls_fp_mul_standard
    lla     a1, 925f
    ADDR    a2, sp, F64_LO
    ADDR    a0, sp, F64_HI
    call    crypto_bls_fp_mul_standard
    C3      crypto_bls_fp_add_standard, sp, F64_A, sp, F64_LO, s1, 0
    LEAVE   F64_SIZE
END_FUNCTION crypto_bls_fp_from_bytes64

/*
 * crypto_bls_fp2_sgn0(a, bit): sgn0 of RFC 9380 section 4.1 for Fp2
 * (sgn0Fp2): s0 or (c0 = 0 and s1), with si the parity of ci, as the u64 1 or 0.
 * The second field canonicalization supplies the CRYPTO_OK return status.
 */
.set SG_C, 0
.set SG_SIZE, 48
LOCAL_FUNCTION crypto_bls_fp2_sgn0
    ENTER   SG_SIZE
    mv      s1, a1
    mv      s2, a0
    C2      crypto_bls_fp_canonical, s2, 0, sp, SG_C
    ld      s3, SG_C(sp)
    andi    s3, s3, 1                       # s0
    IS_ZERO sp, SG_C, 48
    seqz    s4, t0                          # z0
    C2      crypto_bls_fp_canonical, s2, 48, sp, SG_C
    ld      t0, SG_C(sp)
    and     t0, t0, s4                      # z0 and s1
    or      t0, t0, s3
    sd      t0, 0(s1)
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
.set SW_SIZE, 880
LOCAL_FUNCTION crypto_bls_simple_swu
    ENTER   SW_SIZE
    mv      s1, a0
    mv      s2, a1
    lla     s3, 910f                        # A', then B', then Z
    F2SQR   sp, SW_U2, s2, 0         # u2 = u u
    F2MUL   sp, SW_ZU2, s3, 192, sp, SW_U2  # zu2 = Z u2
    F2SQR   sp, SW_DEN, sp, SW_ZU2
    C3      crypto_bls_fp2_add, sp, SW_DEN, sp, SW_ZU2, sp, SW_X1
    IS_ZERO sp, SW_X1, 96
    bnez    t0, 1f
    F2MUL   sp, SW_T, s3, 192, s3, 0        # x1 = B' / (Z A')
    C2      crypto_bls_fp2_inverse, sp, SW_T, sp, SW_S
    F2MUL   sp, SW_X1, s3, 96, sp, SW_S
    j       2f
1:  C2      crypto_bls_fp2_neg, s3, 96, sp, SW_GX # x1 = (-B' / A') (1 + 1 / denom)
    C2      crypto_bls_fp2_inverse, s3, 0, sp, SW_T
    F2MUL   sp, SW_S, sp, SW_GX, sp, SW_T
    C2      crypto_bls_fp2_inverse, sp, SW_X1, sp, SW_T
    ADDR    a0, sp, SW_T
    ADDR    a1, sp, SW_T
    lla     a2, 900f
    addi    a2, a2, BLS_FP_RECORD_ONE
    call    crypto_bls_fp_add               # 1 + c0; c1 unchanged
    F2MUL   sp, SW_X1, sp, SW_S, sp, SW_T
2:  COPY    sp, SW_X, sp, SW_X1, 96
    C2      crypto_bls_swu_g, sp, SW_X, sp, SW_GX # gx1 = x1^3 + A' x1 + B'
    C2      crypto_bls_fp2_sqrt, sp, SW_GX, sp, SW_Y
    beqz    a0, 3f
    F2MUL   sp, SW_X, sp, SW_ZU2, sp, SW_X1 # x2 = zu2 x1
    C2      crypto_bls_swu_g, sp, SW_X, sp, SW_GX
    C2      crypto_bls_fp2_sqrt, sp, SW_GX, sp, SW_Y
    bnez    a0, 8f
3:  C2      crypto_bls_fp2_sgn0, s2, 0, sp, SW_BIT
    C2      crypto_bls_fp2_sgn0, sp, SW_Y, sp, SW_BIT + 8
    addi    a0, sp, SW_X
    mv      t5, s1
    li      t2, 24
81: ld      t3, 0(a0)
    sd      t3, 0(t5)
    addi    a0, a0, 8
    addi    t5, t5, 8
    addi    t2, t2, -1
    bnez    t2, 81b
    ld      t0, SW_BIT(sp)
    ld      t1, SW_BIT + 8(sp)
    beq     t0, t1, 4f
    C2      crypto_bls_fp2_neg, sp, SW_Y, s1, 96
4:  li      a0, CRYPTO_OK
    LEAVE   SW_SIZE
8:  li      a0, CRYPTO_INVALID_ENCODING
    LEAVE   SW_SIZE
END_FUNCTION crypto_bls_simple_swu

/* crypto_bls_swu_g(x, result) -> CRYPTO_OK: x^3 + A' x + B' on E2'. */
.set SV_T, 0
.set SV_U, 96
.set SV_SIZE, 192
LOCAL_FUNCTION crypto_bls_swu_g
    ENTER   SV_SIZE, 0
    mv      s1, a1
    mv      s2, a0
    lla     s3, 910f
    C3      crypto_bls_fp2_mul, s2, 0, s2, 0, sp, SV_T
    C3      crypto_bls_fp2_mul, sp, SV_T, s2, 0, s1, 0
    C3      crypto_bls_fp2_mul, s3, 0, s2, 0, sp, SV_T
    C3      crypto_bls_fp2_add, s1, 0, sp, SV_T, sp, SV_U
    C3      crypto_bls_fp2_add, sp, SV_U, s3, 96, s1, 0
    .option push
    .option norvc
    addi    a0, zero, 0
    .option pop
    LEAVE   SV_SIZE, 0
END_FUNCTION crypto_bls_swu_g

/*
 * crypto_bls_iso_map_g2(xy, point) -> CRYPTO_OK: the 3-isogeny of RFC 9380 appendix E.3
 * (isoMapG2): (x_num / x_den, y' y_num / y_den, 1), or the point at
 * infinity when a denominator is 0.
 */
.set IM_SIZE, 480
LOCAL_FUNCTION crypto_bls_iso_map_g2
    ENTER   IM_SIZE, 0
    mv      s1, a1
    mv      s2, a0
    lla     s3, 913f
    /* Share x^2 and x^3 between all four polynomials. */
    C2      crypto_bls_fp2_square, s2, 0, sp, 0
    C3      crypto_bls_fp2_mul, sp, 0, s2, 0, sp, 96
    /* x numerator */
    C3      crypto_bls_fp2_mul, s3, 288, sp, 96, sp, 192
    C3      crypto_bls_fp2_mul, s3, 192, sp, 0, s1, 96
    C3      crypto_bls_fp2_add, sp, 192, s1, 96, s1, 192
    C3      crypto_bls_fp2_mul, s3, 96, s2, 0, s1, 96
    C3      crypto_bls_fp2_add, s1, 192, s1, 96, s1, 0
    C3      crypto_bls_fp2_add, s1, 0, s3, 0, sp, 192
    /* x denominator */
    C3      crypto_bls_fp2_mul, s3, 480, s2, 0, s1, 96
    C3      crypto_bls_fp2_add, sp, 0, s1, 96, s1, 0
    C3      crypto_bls_fp2_add, s1, 0, s3, 384, sp, 288
    /* y numerator */
    C3      crypto_bls_fp2_mul, s3, 864, sp, 96, sp, 384
    C3      crypto_bls_fp2_mul, s3, 768, sp, 0, s1, 96
    C3      crypto_bls_fp2_add, sp, 384, s1, 96, s1, 192
    C3      crypto_bls_fp2_mul, s3, 672, s2, 0, s1, 96
    C3      crypto_bls_fp2_add, s1, 192, s1, 96, s1, 0
    C3      crypto_bls_fp2_add, s1, 0, s3, 576, sp, 384
    /* y denominator, with k41 = 3 k20 */
    C3      crypto_bls_fp2_mul, s3, 1152, sp, 0, s1, 96
    C3      crypto_bls_fp2_add, sp, 96, s1, 96, s1, 192
    C3      crypto_bls_fp2_add, s3, 384, s3, 384, s1, 0
    C3      crypto_bls_fp2_add, s1, 0, s3, 384, s1, 96
    C3      crypto_bls_fp2_mul, s1, 96, s2, 0, sp, 0
    C3      crypto_bls_fp2_add, s1, 192, sp, 0, s1, 96
    C3      crypto_bls_fp2_add, s1, 96, s3, 960, s1, 0
    /* One inversion for both fractions. Z is one when both denominators are nonzero. */
    C3      crypto_bls_fp2_mul, sp, 288, s1, 0, sp, 0
    C2      crypto_bls_fp2_inverse, sp, 0, sp, 96
    C3      crypto_bls_fp2_mul, sp, 0, sp, 96, s1, 192
    /* 1 - Z adds one to both coordinates at infinity. */
    C3      crypto_bls_fp2_sub, s3, 1056, s1, 192, sp, 0
    /* Recover y and x from the common reciprocal. */
    C3      crypto_bls_fp2_mul, s2, 96, sp, 384, s1, 96
    C3      crypto_bls_fp2_mul, sp, 288, s1, 96, sp, 384
    C3      crypto_bls_fp2_mul, sp, 384, sp, 96, sp, 288
    C3      crypto_bls_fp2_mul, sp, 192, s1, 0, s1, 96
    C3      crypto_bls_fp2_mul, s1, 96, sp, 96, sp, 192
    C3      crypto_bls_fp2_add, sp, 192, sp, 0, s1, 0
    C3      crypto_bls_fp2_add, sp, 288, sp, 0, s1, 96
    .option push
    .option norvc
    addi    a0, zero, 0
    .option pop
    LEAVE   IM_SIZE, 0
END_FUNCTION crypto_bls_iso_map_g2
    /* Preserve the following linked entry addresses. */
    .fill   36, 4, 0x00000013

/*
 * crypto_bls_psi(point, result) -> status: compute the affine endomorphism
 * candidate in scratch, then select it or the original point with a fixed
 * traversal. A zero Z preserves the whole original representation.
 */
.set PS_XY, 0
.set PS_T, 192
.set PS_SIZE, 288
LOCAL_FUNCTION crypto_bls_psi
    ENTER   PS_SIZE
    mv      s2, a0
    mv      s1, a1
    IS_ZERO s2, 192, 96
    snez    s4, t0
    neg     s4, s4

    C2      crypto_bls_g2_affine, s2, 0, sp, PS_XY
    lla     s3, 907f
    COPY    sp, PS_T, sp, PS_XY, 48
    C2      crypto_bls_fp_neg, sp, PS_XY + 48, sp, PS_T + 48
    F2MUL   sp, PS_XY, s3, 0, sp, PS_T
    COPY    sp, PS_T, sp, PS_XY + 96, 48
    C2      crypto_bls_fp_neg, sp, PS_XY + 144, sp, PS_T + 48
    F2MUL   sp, PS_XY + 96, s3, 96, sp, PS_T
    SET_ONE sp, PS_T
    ZERO    sp, PS_T + 48, 48

    mv      a3, s2
    mv      a4, sp
    mv      a5, s1
    mv      a6, s4
    li      a2, 36
81:
    ld      a0, 0(a3)
    ld      a1, 0(a4)
    xor     a1, a1, a0
    and     a1, a1, a6
    xor     a0, a0, a1
    sd      a0, 0(a5)
    addi    a3, a3, 8
    addi    a4, a4, 8
    addi    a5, a5, 8
    addi    a2, a2, -1
    bnez    a2, 81b
    li      a0, 0
    LEAVE   PS_SIZE
END_FUNCTION crypto_bls_psi
    .space  16, 0  # keep the following verified symbol placements

/*
 * crypto_bls_psi2(point) -> status: normalize finite points while keeping all
 * three coordinates at infinity. Once the affine child and zero mask have
 * consumed the input, use Z as an exclusive temporary for each result.
 */
.set P2_XY, 0
.set P2_SIZE, 192
.macro P2_SELECT
    addi    a4, s1, 192
    mv      a5, s2
    li      a2, 12
.Lpsi2_select_\@:
    ld      a0, 0(a3)
    ld      a1, 0(a4)
    xor     a1, a1, a0
    and     a1, a1, a5
    xor     a0, a0, a1
    sd      a0, 0(a3)
    addi    a3, a3, 8
    addi    a4, a4, 8
    addi    a2, a2, -1
    bnez    a2, .Lpsi2_select_\@
.endm
LOCAL_FUNCTION crypto_bls_psi2
.Lpsi2_layout_start:
    ENTER   P2_SIZE
    mv      s1, a0
    IS_ZERO s1, 192, 96
    snez    s2, t0
    neg     s2, s2

    C2      crypto_bls_g2_affine, s1, 0, sp, P2_XY
    ADDR    a0, sp, P2_XY
    lla     a1, 908f
    ADDR    a2, s1, 192
    call    crypto_bls_fp2_mul_fp
    mv      a3, s1
    P2_SELECT

    C2      crypto_bls_fp2_neg, sp, P2_XY + 96, s1, 192
    addi    a3, s1, 96
    P2_SELECT

    lla     a4, 900f
    addi    a4, a4, BLS_FP_RECORD_ONE
    addi    a3, s1, 192
    li      a2, 6
.Lpsi2_write_z:
    ld      a0, 0(a4)
    and     a0, a0, a5
    sd      a0, 0(a3)
    addi    a4, a4, 8
    addi    a3, a3, 8
    addi    a2, a2, -1
    bnez    a2, .Lpsi2_write_z
    li      a0, 0
    li      a2, 6
.Lpsi2_zero_z:
    sd      a0, 0(a3)
    addi    a3, a3, 8
    addi    a2, a2, -1
    bnez    a2, .Lpsi2_zero_z
    LEAVE   P2_SIZE
END_FUNCTION crypto_bls_psi2
.purgem P2_SELECT

/* crypto_bls_g2_mul_neg_x(point, positive, result) -> status: |x| * point and x * point, with the negative BLS parameter x = -|x| (mulNegX). */
LOCAL_FUNCTION crypto_bls_g2_mul_neg_x
    ENTER   0, 0
    mv      s1, a1
    mv      s2, a2
    lla     a1, 926f
    mv      a2, s1
    call    crypto_bls_g2_mul
    mv      a0, s1
    mv      a1, s2
    call    crypto_bls_g2_neg
    LEAVE   0, 0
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
    ENTER   0
    mv      s1, a2
    mv      s2, a0
    mv      s3, a1
    C3      crypto_bls_g2_mul_neg_x, s2, 0, s1, 0, s3, CC_T1 # t1 = x P, retain -t1 in result
    C2      crypto_bls_psi, s2, 0, s3, CC_T2 # t2 = psi(P)
    C2      crypto_bls_g2_double, s2, 0, s3, CC_T3 # t3 = psi2(2 P)
    /* Psi2 borrows only t3. Preserve the existing call-site footprint. */
    ADDR    a0, s3, CC_T3
    .2byte  0x0001
    call    crypto_bls_psi2
    C2      crypto_bls_g2_neg, s3, CC_T2, s3, CC_T4    # t5 = t3 - t2
    C3      crypto_bls_g2_add, s3, CC_T3, s3, CC_T4, s3, CC_T5
    C3      crypto_bls_g2_add, s3, CC_T1, s3, CC_T2, s3, CC_T3 # t3 = t1 + t2
    C3      crypto_bls_g2_mul_neg_x, s3, CC_T3, s3, CC_T1, s3, CC_T4 # t4 = x t3
    C3      crypto_bls_g2_add, s3, CC_T5, s3, CC_T4, s3, CC_T2 # t2 = t5 + t4
    C3      crypto_bls_g2_add, s3, CC_T2, s1, 0, s3, CC_T3
    C2      crypto_bls_g2_neg, s2, 0, s3, CC_T4    # result = t3 - P
    C3      crypto_bls_g2_add, s3, CC_T3, s3, CC_T4, s1, 0
    li      a0, 0
    LEAVE   0
END_FUNCTION crypto_bls_clear_cofactor

/*
 * crypto_bls_hash_to_g2_point(message, dst, work, point): hashToG2 into a
 * point of G2. work holds the H2C work area of include/bls12381.inc.
 */
/* The 280-byte ByteList is live until hash_to_field consumes it.
 * u0 can reuse the beginning of the retired XMD workspace. */
.set HW_BUF, 8
.set HW_U, HW_BUF + 24
.set HW_U0, 1704
.set HW_U1, 352
.set HW_XY0, 448
.set HW_XY1, 640
.set HW_Q0, 832
.set HW_Q1, 1120
.set HW_LEN, 0
.set HW_P, 1416
.set HW_CC, 1704
.set HW_XMD, 1704
LOCAL_FUNCTION crypto_bls_hash_to_g2_point
    ENTER   0
    mv      s3, a2                          # work
    mv      s4, a3                          # point
    li      t0, 256
    sd      t0, HW_LEN(s3)
    li      t0, 280
    sd      t0, HW_BUF(s3)
    ld      t0, CRYPTO_BYTES_COUNT(a0)
    ld      t1, CRYPTO_BYTES_COUNT(a1)
    add     t0, t0, t1
    addi    t0, t0, 696
    ADDR    a3, s3, HW_XMD
    sd      t0, 0(a3)                       # nested work.size
    ADDR    a4, s3, HW_BUF
    call    crypto_bls_xmd
    C2      crypto_bls_fp_from_bytes64, s3, HW_U, s3, HW_U0 # hash_to_field: u0, u1
    C2      crypto_bls_fp_from_bytes64, s3, HW_U + 64, s3, HW_U0 + 48
    C2      crypto_bls_fp_from_bytes64, s3, HW_U + 128, s3, HW_U1
    C2      crypto_bls_fp_from_bytes64, s3, HW_U + 192, s3, HW_U1 + 48
    C2      crypto_bls_simple_swu, s3, HW_XY0, s3, HW_U0
    bnez    a0, 9f
    C2      crypto_bls_simple_swu, s3, HW_XY1, s3, HW_U1
    bnez    a0, 9f
    C2      crypto_bls_iso_map_g2, s3, HW_XY0, s3, HW_Q0
    C2      crypto_bls_iso_map_g2, s3, HW_XY1, s3, HW_Q1
    C3      crypto_bls_g2_add, s3, HW_Q0, s3, HW_Q1, s3, HW_XY0
    C3      crypto_bls_clear_cofactor, s3, HW_XY0, s3, HW_CC, s4, 0
    li      a0, CRYPTO_OK
9:  LEAVE   0
END_FUNCTION crypto_bls_hash_to_g2_point

/*
 * crypto_bls_expand_message_xmd(message, dst, length, scratch, uniform) ->
 * status: checks length, scratch and uniform, then crypto_bls_xmd.
 */
FUNCTION crypto_bls_expand_message_xmd
    ENTER   0
    ld      s6, 0(a2)                       # length
    li      t0, CRYPTO_BLS_XMD_MAX_LENGTH
    bgtu    s6, t0, 7f
    ld      t0, CRYPTO_BYTES_COUNT(a0)      # scratch: CRYPTO_BLS_H2C_SCRATCH + message + dst
    ld      t1, CRYPTO_BYTES_COUNT(a1)
    add     t0, t0, t1
    bltu    t0, t1, 8f
    li      t1, CRYPTO_BLS_H2C_SCRATCH
    add     t0, t0, t1
    bltu    t0, t1, 8f
    ld      t1, 0(a3)
    bltu    t1, t0, 8f
    addi    t0, s6, CRYPTO_BYTES_FIXED      # uniform: 24 + length
    ld      t1, 0(a4)
    bltu    t1, t0, 8f
    call    crypto_bls_xmd
    LEAVE   0
7:  li      a0, CRYPTO_BLS_XMD_LENGTH
    LEAVE   0
8:  li      a0, CRYPTO_BUFFER_TOO_SMALL
    LEAVE   0
END_FUNCTION crypto_bls_expand_message_xmd
    /* Keep subsequent code and constants at their pinned offsets. */
    .rept   8
    nop
    .endr

/*
 * crypto_bls_hash_to_g2(message, dst, scratch, point) -> status: checks
 * scratch, hashes, and writes the affine coordinates (hashToG2Export).
 */
.set HG_XY, 0
.set HG_SIZE, 192
FUNCTION crypto_bls_hash_to_g2
    ENTER   HG_SIZE
    mv      s1, a0
    mv      s2, a1
    mv      s3, a2
    mv      s4, a3
    ld      t0, CRYPTO_BYTES_COUNT(s1)
    ld      t1, CRYPTO_BYTES_COUNT(s2)
    add     t0, t0, t1
    li      t1, CRYPTO_BLS_H2C_SCRATCH
    add     t0, t0, t1
    ld      t1, 0(s3)
    bltu    t1, t0, 8f
    ADDR    s5, s3, 8                       # work
    mv      a0, s1
    mv      a1, s2
    mv      a2, s5
    ADDR    a3, s5, HW_P
    call    crypto_bls_hash_to_g2_point
    bnez    a0, 9f
    IS_ZERO s5, HW_P + 192, 96
    beqz    t0, 7f
    C2      crypto_bls_g2_affine, s5, HW_P, sp, HG_XY
    C2      crypto_bls_fp_to_bytes, sp, HG_XY, s4, 0
    C2      crypto_bls_fp_to_bytes, sp, HG_XY + 48, s4, 48
    C2      crypto_bls_fp_to_bytes, sp, HG_XY + 96, s4, 96
    C2      crypto_bls_fp_to_bytes, sp, HG_XY + 144, s4, 144
    li      a0, CRYPTO_OK
9:  LEAVE   HG_SIZE
7:  li      a0, CRYPTO_BLS_POINT_AT_INFINITY
    LEAVE   HG_SIZE
8:  li      a0, CRYPTO_BUFFER_TOO_SMALL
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
    LOAD_BE64 a2, a0, 24, t6
    LOAD_BE64 a3, a0, 16, t6
    LOAD_BE64 a4, a0, 8, t6
    LOAD_BE64 a5, a0, 0, t6
    or      t0, a2, a3
    or      t1, a4, a5
    or      t5, t0, t1
    snez    t5, t5
    lla     t4, 924f                        # below r?
    li      t0, 0
    ld      t1, 0(t4)
    BORROWOF a2, t1, t0, t2, t3
    ld      t1, 8(t4)
    BORROWOF a3, t1, t0, t2, t3
    ld      t1, 16(t4)
    BORROWOF a4, t1, t0, t2, t3
    ld      t1, 24(t4)
    BORROWOF a5, t1, t0, t2, t3
    and     t0, t0, t5                  # accept iff nonzero and below r
    beqz    t0, 8f
    sd      a2, 0(a1)
    sd      a3, 8(a1)
    sd      a4, 16(a1)
    sd      a5, 24(a1)
    li      a0, CRYPTO_OK
    ret
8:  li      a0, CRYPTO_INVALID_PRIVATE_KEY
    ret
END_FUNCTION crypto_bls_secret_key

/* crypto_bls_sk_to_pk(secret_key, public_key) -> status: skToPk. */
.set SP_K, 0
.set SP_P, 32
.set SP_Q, 176
.set SP_SIZE, 320
FUNCTION crypto_bls_sk_to_pk
    ENTER   SP_SIZE
    mv      s1, a0
    mv      s2, a1
    mv      a0, s1
    ADDR    a1, sp, SP_K
    call    crypto_bls_secret_key
    bnez    a0, 9f
    lla     t0, 904f                        # the generator of G1: (x, y, 1)
    COPY    sp, SP_P, t0, 0, 96
    SET_ONE sp, SP_P + 96
    C3      crypto_bls_g1_mul, sp, SP_P, sp, SP_K, sp, SP_Q
    G2      crypto_bls_g1_compress, sp, SP_Q, s2, 0
    li      a0, CRYPTO_OK
9:  LEAVE   SP_SIZE
END_FUNCTION crypto_bls_sk_to_pk

/*
 * crypto_bls_sign(secret_key, message, scratch, signature) -> status: sign:
 * the compressed SK * H(message), H the hash to G2 under the DST.
 * scratch: Q at work + 0, the hash work at work + 288.
 */
.set SN_K, 0
.set SN_SIZE, 32
FUNCTION crypto_bls_sign
    ENTER   SN_SIZE
    mv      s1, a0
    mv      s2, a1
    mv      s3, a2
    mv      s4, a3
    mv      a0, s1
    mv      a1, sp
    call    crypto_bls_secret_key
    bnez    a0, 9f
    ld      t0, CRYPTO_BYTES_COUNT(s2)
    li      t1, CRYPTO_BLS_SCRATCH
    add     t0, t0, t1
    ld      t1, 0(s3)
    bltu    t1, t0, 8f
    ADDR    s5, s3, 8                       # work
    mv      a0, s2
    lla     a1, 931f                        # the DST, as a ByteList
    ADDR    a2, s5, 288
    mv      a3, s5
    call    crypto_bls_hash_to_g2_point
    bnez    a0, 9f
    mv      a0, s5
    mv      a1, sp
    addi    a2, s5, 288
    call    crypto_bls_g2_mul
    G2      crypto_bls_g2_compress, s5, 288, s4, 0
    li      a0, CRYPTO_OK
9:  LEAVE   SN_SIZE
8:  li      a0, CRYPTO_BUFFER_TOO_SMALL
    LEAVE   SN_SIZE
END_FUNCTION crypto_bls_sign

/*
 * crypto_bls_key_validate_point(public_key, point) -> status: G1.keyValidatePoint:
 * decompression, not the point at infinity, in the subgroup.
 * CRYPTO_INVALID_PUBLIC_KEY otherwise; nothing is written then.
 */
.set KV_P, 0
.set KV_V, 144
.set KV_SIZE, 160
LOCAL_FUNCTION crypto_bls_key_validate_point
    ENTER   KV_SIZE
    mv      s1, a0
    mv      s2, a1
    mv      a1, sp
    call    crypto_bls_g1_uncompress
    bnez    a0, 8f
    IS_ZERO sp, KV_P + 96, 48
    beqz    t0, 8f
    C2      crypto_bls_g1_in_subgroup, sp, KV_P, sp, KV_V
    ld      t0, KV_V(sp)
    beqz    t0, 8f
    COPY    s2, 0, sp, KV_P, 144
    li      a0, CRYPTO_OK
    LEAVE   KV_SIZE
8:  li      a0, CRYPTO_INVALID_PUBLIC_KEY
    LEAVE   KV_SIZE
END_FUNCTION crypto_bls_key_validate_point

/* crypto_bls_key_validate(public_key, valid) -> status: keyValidate, as 1 or 0. */
.set KW_P, 0
.set KW_SIZE, 144
FUNCTION crypto_bls_key_validate
    ENTER   KW_SIZE
    mv      s2, a1
    mv      a1, sp
    call    crypto_bls_key_validate_point
    addi    t0, a0, -CRYPTO_OK
    seqz    t0, t0
    sd      t0, 0(s2)
    li      a0, CRYPTO_OK
    LEAVE   KW_SIZE
END_FUNCTION crypto_bls_key_validate

/* crypto_bls_aggregate(signatures, signature) -> status: aggregate. */
.set AG_ACC, 0
.set AG_P, 288
.set AG_SIZE, 864
FUNCTION crypto_bls_aggregate
    ENTER   AG_SIZE
    mv      s1, a0
    mv      s2, a1
    ld      s3, CRYPTO_BLS_LIST_OFFSET(s1)  # offset, count
    ld      s4, CRYPTO_BLS_LIST_COUNT(s1)
    beqz    s4, 7f
    add     s3, s1, s3
    SET_ONE sp, AG_ACC                      # the point at infinity
    ZERO    sp, AG_ACC + 48, 48
    SET_ONE sp, AG_ACC + 96
    ZERO    sp, AG_ACC + 144, 144
    mv      s5, sp
    addi    s6, sp, 576
1:  mv      a0, s3
    ADDR    a1, sp, AG_P
    call    crypto_bls_g2_uncompress
    bnez    a0, 8f
    C3      crypto_bls_g2_add, s5, 0, sp, AG_P, s6, 0
    mv      t0, s5
    mv      s5, s6
    mv      s6, t0
    ADDR    s3, s3, 96
    addi    s4, s4, -1
    bnez    s4, 1b
    G2      crypto_bls_g2_compress, s5, 0, s2, 0
    li      a0, CRYPTO_OK
    j       6f
7:  li      a0, CRYPTO_EMPTY_LIST
    j       6f
8:  li      a0, CRYPTO_INVALID_SIGNATURE
6:
    LEAVE   AG_SIZE
END_FUNCTION crypto_bls_aggregate
/* Keep subsequent linked entry addresses stable. */
.space 100

/*
 * crypto_bls_aggregate_keys(public_keys, point) -> status: the sum of the
 * keys, each through crypto_bls_key_validate_point, from the point at
 * infinity. CRYPTO_EMPTY_LIST or CRYPTO_INVALID_PUBLIC_KEY otherwise.
 */
.set AK_ACC, 0
.set AK_P, 144
.set AK_NEXT, 240
.set AK_SIZE, 384
LOCAL_FUNCTION crypto_bls_aggregate_keys
    ENTER   AK_SIZE
    mv      s1, a0
    mv      s2, a1
    ld      s3, CRYPTO_BLS_LIST_OFFSET(s1)  # offset, count
    ld      s4, CRYPTO_BLS_LIST_COUNT(s1)
    beqz    s4, 7f
    add     s3, s1, s3
    SET_ONE sp, AK_ACC
    SET_ONE sp, AK_ACC + 48
    ZERO    sp, AK_ACC + 96, 48
1:  mv      a0, s3
    ADDR    a1, sp, AK_P
    call    crypto_bls_key_validate_point
    bnez    a0, 9f
    C3      crypto_bls_g1_add_affine, sp, AK_ACC, sp, AK_P, sp, AK_NEXT  # the key has Z = 1
    addi    a2, sp, AK_NEXT
    mv      a3, sp
    addi    a4, sp, 144
91: ld      a5, 0(a2)
    sd      a5, 0(a3)
    addi    a2, a2, 8
    addi    a3, a3, 8
    bne     a3, a4, 91b
    ADDR    s3, s3, 48
    addi    s4, s4, -1
    bnez    s4, 1b
    COPY    s2, 0, sp, AK_ACC, 144
    li      a0, CRYPTO_OK
9:  LEAVE   AK_SIZE
7:  li      a0, CRYPTO_EMPTY_LIST
    j       9b
END_FUNCTION crypto_bls_aggregate_keys

/* crypto_bls_eth_aggregate_pubkeys(public_keys, public_key) -> status: ethAggregatePubkeys. */
.set EA_P, 0
.set EA_SIZE, 144
FUNCTION crypto_bls_eth_aggregate_pubkeys
    ENTER   EA_SIZE
    mv      s2, a1
    mv      a1, sp
    call    crypto_bls_aggregate_keys
    bnez    a0, 9f
    G2      crypto_bls_g1_compress, sp, EA_P, s2, 0
    li      a0, CRYPTO_OK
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
    .zero   106

/* crypto_bls_fp6_sub(a, b, result): subtract three Fp2 coefficients into disjoint output. */
LOCAL_FUNCTION crypto_bls_fp6_sub
    addi    sp, sp, -32
    UNWIND_ALLOC 32
    sd      ra, 0(sp)
    UNWIND_SAVE ra, 0
    sd      s1, 8(sp)
    UNWIND_SAVE s1, 8
    sd      s2, 16(sp)
    UNWIND_SAVE s2, 16
    sd      s3, 24(sp)
    UNWIND_SAVE s3, 24
    UNWIND_END_PROLOGUE
    mv      s1, a0
    mv      s2, a1
    mv      s3, a2
    call    crypto_bls_fp2_sub
    C3      crypto_bls_fp2_sub, s1, 96, s2, 96, s3, 96
    C3      crypto_bls_fp2_sub, s1, 192, s2, 192, s3, 192
    UNWIND_BEGIN_EPILOGUE
    ld      s3, 24(sp)
    UNWIND_RESTORE s3
    ld      s2, 16(sp)
    UNWIND_RESTORE s2
    ld      s1, 8(sp)
    UNWIND_RESTORE s1
    ld      ra, 0(sp)
    UNWIND_RESTORE ra
    addi    sp, sp, 32
    UNWIND_FREE 32
    UNWIND_END_EPILOGUE
    ret
END_FUNCTION crypto_bls_fp6_sub
    /* Upper halfword for Sail’s four-byte fetch at the compressed RET. */
    .2byte  0x0001

/* Preserve the extent before downstream linked entries. */
    .space 134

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
.set M6_SIZE, 480
LOCAL_FUNCTION crypto_bls_fp6_mul
    ENTER   M6_SIZE, 0
    mv      s1, a2
    mv      s2, a0
    mv      s3, a1
    /* Alternate destinations to keep every Fp2 result disjoint. */
    C3      crypto_bls_fp2_mul, s2, 0, s3, 0, sp, M6_T0
    C3      crypto_bls_fp2_mul, s2, 96, s3, 96, sp, M6_T1
    C3      crypto_bls_fp2_mul, s2, 192, s3, 192, sp, M6_T2
    C3      crypto_bls_fp2_add, s2, 96, s2, 192, sp, M6_S
    C3      crypto_bls_fp2_add, s3, 96, s3, 192, sp, M6_U
    C3      crypto_bls_fp2_mul, sp, M6_S, sp, M6_U, s1, 0
    C3      crypto_bls_fp2_sub, s1, 0, sp, M6_T1, sp, M6_S
    C3      crypto_bls_fp2_sub, sp, M6_S, sp, M6_T2, s1, 0
    C2      crypto_bls_fp2_mul_nr, s1, 0, sp, M6_S
    C3      crypto_bls_fp2_add, sp, M6_S, sp, M6_T0, s1, 0
    C3      crypto_bls_fp2_add, s2, 0, s2, 96, sp, M6_S
    C3      crypto_bls_fp2_add, s3, 0, s3, 96, sp, M6_U
    C3      crypto_bls_fp2_mul, sp, M6_S, sp, M6_U, s1, 96
    C3      crypto_bls_fp2_sub, s1, 96, sp, M6_T0, sp, M6_U
    C3      crypto_bls_fp2_sub, sp, M6_U, sp, M6_T1, sp, M6_S
    C2      crypto_bls_fp2_mul_nr, sp, M6_T2, sp, M6_U
    C3      crypto_bls_fp2_add, sp, M6_S, sp, M6_U, s1, 96
    C3      crypto_bls_fp2_add, s2, 0, s2, 192, sp, M6_S
    C3      crypto_bls_fp2_add, s3, 0, s3, 192, sp, M6_U
    C3      crypto_bls_fp2_mul, sp, M6_S, sp, M6_U, s1, 192
    C3      crypto_bls_fp2_sub, s1, 192, sp, M6_T0, sp, M6_U
    C3      crypto_bls_fp2_sub, sp, M6_U, sp, M6_T2, sp, M6_S
    C3      crypto_bls_fp2_add, sp, M6_S, sp, M6_T1, s1, 192
    .option push
    .option norvc
    addi    a0, zero, 0
    .option pop
    LEAVE   M6_SIZE, 0
END_FUNCTION crypto_bls_fp6_mul
    /* Keep the subsequent linked routines at their original offsets. */
    .space 32

/* crypto_bls_fp6_mul_v(a, result): a v = (xi a2, a0, a1) (Fp6.mulByV). The buffers are disjoint. */
.set MV_T, 0
.set MV_SIZE, 96
LOCAL_FUNCTION crypto_bls_fp6_mul_v
    ENTER   MV_SIZE
    mv      s1, a1
    mv      s2, a0
    C2      crypto_bls_fp2_mul_nr, s2, 192, sp, MV_T
    COPY    s1, 192, s2, 96, 96
    COPY    s1, 96, s2, 0, 96
    COPY    s1, 0, sp, MV_T, 96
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
.set N6_SIZE, 480
LOCAL_FUNCTION crypto_bls_fp6_inverse
    ENTER   N6_SIZE, 0             # s0 is unused; retain the frame layout
    mv      s1, a1
    mv      s2, a0
    /* Rotate the determinant through result[0] after its first write. */
    C2      crypto_bls_fp2_square, s2, 0, sp, N6_T2
    C3      crypto_bls_fp2_mul, s2, 96, s2, 192, sp, N6_D
    C2      crypto_bls_fp2_mul_nr, sp, N6_D, sp, N6_U
    C3      crypto_bls_fp2_sub, sp, N6_T2, sp, N6_U, sp, N6_T0
    C2      crypto_bls_fp2_square, s2, 192, sp, N6_T2
    C2      crypto_bls_fp2_mul_nr, sp, N6_T2, sp, N6_D
    C3      crypto_bls_fp2_mul, s2, 0, s2, 96, sp, N6_U
    C3      crypto_bls_fp2_sub, sp, N6_D, sp, N6_U, sp, N6_T1
    C2      crypto_bls_fp2_square, s2, 96, sp, N6_D
    C3      crypto_bls_fp2_mul, s2, 0, s2, 192, sp, N6_U
    C3      crypto_bls_fp2_sub, sp, N6_D, sp, N6_U, sp, N6_T2
    C3      crypto_bls_fp2_mul, s2, 0, sp, N6_T0, sp, N6_D
    C3      crypto_bls_fp2_mul, s2, 192, sp, N6_T1, s1, 0
    C2      crypto_bls_fp2_mul_nr, s1, 0, sp, N6_U
    C3      crypto_bls_fp2_add, sp, N6_D, sp, N6_U, s1, 0
    C3      crypto_bls_fp2_mul, s2, 96, sp, N6_T2, sp, N6_D
    C2      crypto_bls_fp2_mul_nr, sp, N6_D, sp, N6_U
    C3      crypto_bls_fp2_add, s1, 0, sp, N6_U, sp, N6_D
    C2      crypto_bls_fp2_inverse, sp, N6_D, sp, N6_U
    C3      crypto_bls_fp2_mul, sp, N6_T0, sp, N6_U, s1, 0
    C3      crypto_bls_fp2_mul, sp, N6_T1, sp, N6_U, s1, 96
    C3      crypto_bls_fp2_mul, sp, N6_T2, sp, N6_U, s1, 192
    .option push
    .option norvc
    addi    a0, zero, 0
    .option pop
    LEAVE   N6_SIZE, 0
END_FUNCTION crypto_bls_fp6_inverse

/* ---------------------------------------------------------------- Fp12 (Fp12.lean) */

/*
 * crypto_bls_fp12_mul(a, b, result): a * b (Fp12.mul): t0 = a0 b0, t1 = a1
 * b1, c0 = t0 + v t1, c1 = (a0 + a1)(b0 + b1) - t0 - t1. The output is disjoint from both inputs.
 */
.set M12_T0, 0
.set M12_T1, 288
.set M12_SA, 576
.set M12_SB, 864
.set M12_SIZE, 1152
LOCAL_FUNCTION crypto_bls_fp12_mul
    ENTER   M12_SIZE, 0
    mv      s1, a2
    mv      s2, a0
    mv      s3, a1
    F6MUL   sp, M12_T0, s2, 0, s3, 0
    F6MUL   sp, M12_T1, s2, 288, s3, 288
    F6ADD   sp, M12_SA, s2, 0, s2, 288
    F6ADD   sp, M12_SB, s3, 0, s3, 288
    F6MUL   s1, 0, sp, M12_SA, sp, M12_SB
    F6SUB   sp, M12_SB, s1, 0, sp, M12_T0
    F6SUB   s1, 288, sp, M12_SB, sp, M12_T1
    C2      crypto_bls_fp6_mul_v, sp, M12_T1, sp, M12_SB
    F6ADD   s1, 0, sp, M12_T0, sp, M12_SB
    .option push
    .option norvc
    addi    a0, zero, 0
    .option pop
    LEAVE   M12_SIZE, 0
END_FUNCTION crypto_bls_fp12_mul
    .option push
    .option norvc
    nop
    .option pop
    .space 28  /* Preserve subsequent linked addresses. */

/* crypto_bls_fp12_conjugate(a, result): (a0, -a1), with disjoint buffers. */
LOCAL_FUNCTION crypto_bls_fp12_conjugate
    ENTER   0
    mv      s1, a1
    mv      s2, a0
    COPY    s1, 0, s2, 0, 288
    C2      crypto_bls_fp6_neg, s2, 288, s1, 288
    LEAVE   0
END_FUNCTION crypto_bls_fp12_conjugate

/*
 * crypto_bls_fp12_inverse(a, result): (a0 / n, -a1 / n), n = a0^2 - v a1^2
 * (Fp12.inverse). The input and output are disjoint.
 */
.set N12_N, 0
.set N12_U, 288
.set N12_SIZE, 576
LOCAL_FUNCTION crypto_bls_fp12_inverse
    ENTER   N12_SIZE, 0
    mv      s1, a1
    mv      s2, a0
    F6MUL   s1, 0, s2, 0, s2, 0
    F6MUL   sp, N12_N, s2, 288, s2, 288
    C2      crypto_bls_fp6_mul_v, sp, N12_N, sp, N12_U
    F6SUB   sp, N12_N, s1, 0, sp, N12_U
    C2      crypto_bls_fp6_inverse, sp, N12_N, sp, N12_U
    F6MUL   sp, N12_N, s2, 288, sp, N12_U
    C2      crypto_bls_fp6_neg, sp, N12_N, s1, 288
    F6MUL   s1, 0, s2, 0, sp, N12_U
    .option push
    .option norvc
    addi    a0, zero, 0
    .option pop
    LEAVE   N12_SIZE, 0
    /* Keep following linked code at its existing offsets. */
    .option push
    .option norvc
    nop
    .option pop
END_FUNCTION crypto_bls_fp12_inverse

/*
 * crypto_bls_fp12_frobenius(a, result) -> status. Multiply the conjugate
 * of each coefficient of w^k by g^k in a separate result buffer. The final
 * Fp2 product returns zero, which the loop test and epilogue preserve.
 */
.set FR_T, 0
.set FR_SIZE, 96
LOCAL_FUNCTION crypto_bls_fp12_frobenius
    ENTER   FR_SIZE
    mv      s1, a1
    mv      s2, a0
    lla     s3, 909f                        # g^0, ..., g^5
    li      s4, 0                           # component: offset in a, then power of g
1:  lla     t0, 932f
    slli    t1, s4, 2
    add     t0, t0, t1
    lhu     s5, 0(t0)                       # offset of a_k in a
    lhu     s6, 2(t0)                       # k
    add     t1, s2, s5
    COPY    sp, FR_T, t1, 0, 48             # conj: c0, then -c1
    addi    a0, t1, 48
    ADDR    a1, sp, FR_T + 48
    call    crypto_bls_fp_neg
    li      t0, 96
    mul     a1, s6, t0
    add     a1, a1, s3
    add     a2, s1, s5
    ADDR    a0, sp, FR_T
    call    crypto_bls_fp2_mul
    ADDR    s4, s4, 1
    li      t0, 6
    bltu    s4, t0, 1b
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
.set CS_SIZE, 480
LOCAL_FUNCTION crypto_bls_fp12_cyclotomic_square
    ENTER   CS_SIZE, 0
    mv      s1, a1
    mv      s2, a0
    addi    s3, a0, 288
    /* r0, r1 quartic square and recombination. */
    C3      crypto_bls_fp2_mul, s2, 0, s3, 96, sp, 0
    C3      crypto_bls_fp2_add, s2, 0, s3, 96, sp, 96
    C2      crypto_bls_fp2_mul_nr, s3, 96, sp, 192
    C3      crypto_bls_fp2_add, sp, 192, s2, 0, sp, 288
    C3      crypto_bls_fp2_mul, sp, 96, sp, 288, sp, 384
    C3      crypto_bls_fp2_sub, sp, 384, sp, 0, sp, 96
    C2      crypto_bls_fp2_mul_nr, sp, 0, sp, 192
    C3      crypto_bls_fp2_sub, sp, 96, sp, 192, sp, 288
    C3      crypto_bls_fp2_add, sp, 0, sp, 0, sp, 96
    C3      crypto_bls_fp2_sub, sp, 288, s2, 0, sp, 192
    C3      crypto_bls_fp2_add, sp, 192, sp, 192, sp, 384
    C3      crypto_bls_fp2_add, sp, 384, sp, 288, s1, 0
    C3      crypto_bls_fp2_add, sp, 96, s3, 96, sp, 192
    C3      crypto_bls_fp2_add, sp, 192, sp, 192, sp, 384
    C3      crypto_bls_fp2_add, sp, 384, sp, 96, s1, 384
    /* r2, r3 quartic square and recombination. */
    C3      crypto_bls_fp2_mul, s3, 0, s2, 192, sp, 0
    C3      crypto_bls_fp2_add, s3, 0, s2, 192, sp, 96
    C2      crypto_bls_fp2_mul_nr, s2, 192, sp, 192
    C3      crypto_bls_fp2_add, sp, 192, s3, 0, sp, 288
    C3      crypto_bls_fp2_mul, sp, 96, sp, 288, sp, 384
    C3      crypto_bls_fp2_sub, sp, 384, sp, 0, sp, 96
    C2      crypto_bls_fp2_mul_nr, sp, 0, sp, 192
    C3      crypto_bls_fp2_sub, sp, 96, sp, 192, sp, 288
    C3      crypto_bls_fp2_add, sp, 0, sp, 0, sp, 96
    C3      crypto_bls_fp2_sub, sp, 288, s2, 96, sp, 192
    C3      crypto_bls_fp2_add, sp, 192, sp, 192, sp, 384
    C3      crypto_bls_fp2_add, sp, 384, sp, 288, s1, 96
    C3      crypto_bls_fp2_add, sp, 96, s3, 192, sp, 192
    C3      crypto_bls_fp2_add, sp, 192, sp, 192, sp, 384
    C3      crypto_bls_fp2_add, sp, 384, sp, 96, s1, 480
    /* r4, r5 quartic square and recombination. */
    C3      crypto_bls_fp2_mul, s2, 96, s3, 192, sp, 0
    C3      crypto_bls_fp2_add, s2, 96, s3, 192, sp, 96
    C2      crypto_bls_fp2_mul_nr, s3, 192, sp, 192
    C3      crypto_bls_fp2_add, sp, 192, s2, 96, sp, 288
    C3      crypto_bls_fp2_mul, sp, 96, sp, 288, sp, 384
    C3      crypto_bls_fp2_sub, sp, 384, sp, 0, sp, 96
    C2      crypto_bls_fp2_mul_nr, sp, 0, sp, 192
    C3      crypto_bls_fp2_sub, sp, 96, sp, 192, sp, 288
    C3      crypto_bls_fp2_add, sp, 0, sp, 0, sp, 96
    C3      crypto_bls_fp2_sub, sp, 288, s2, 192, sp, 192
    C3      crypto_bls_fp2_add, sp, 192, sp, 192, sp, 384
    C3      crypto_bls_fp2_add, sp, 384, sp, 288, s1, 192
    C2      crypto_bls_fp2_mul_nr, sp, 96, sp, 288
    C3      crypto_bls_fp2_add, sp, 288, s3, 0, sp, 192
    C3      crypto_bls_fp2_add, sp, 192, sp, 192, sp, 384
    C3      crypto_bls_fp2_add, sp, 384, sp, 288, s1, 288
    .option push
    .option norvc
    addi    a0, zero, 0
    .option pop
    LEAVE   CS_SIZE, 0
END_FUNCTION crypto_bls_fp12_cyclotomic_square
    .space 16  /* Preserve subsequent linked addresses. */

/*
 * crypto_bls_fp12_cyclotomic_pow(base, exponent, result): base^e
 * (Fp12.powNat) for base in the cyclotomic subgroup, with e the u64 at
 * exponent, a public value. Starts with base at the top set bit of e, then
 * squares with crypto_bls_fp12_cyclotomic_square, and multiplies by base where
 * a bit of e is 1. result must not be base.
 */
LOCAL_FUNCTION crypto_bls_fp12_cyclotomic_pow
    addi    sp, sp, -624
    UNWIND_ALLOC 624
    sd      ra, 576(sp)
    UNWIND_SAVE ra, 576
    sd      s1, 584(sp)
    UNWIND_SAVE s1, 584
    sd      s2, 592(sp)
    UNWIND_SAVE s2, 592
    sd      s3, 600(sp)
    UNWIND_SAVE s3, 600
    sd      s4, 608(sp)
    UNWIND_SAVE s4, 608
    UNWIND_END_PROLOGUE
    mv      s1, a2
    mv      s2, a0
    ld      s3, 0(a1)
    bnez    s3, 1f
    SET_ONE s1, 0                           # e = 0: 1
    ZERO    s1, 48, 528
    j       9f
1:  COPY    s1, 0, s2, 0, 576
    li      s4, 63                          # the top set bit
6:  srl     t0, s3, s4
    bnez    t0, 7f
    addi    s4, s4, -1
    j       6b
7:  addi    s4, s4, -1                      # the bit below it
    bltz    s4, 9f
2:  C2      crypto_bls_fp12_cyclotomic_square, s1, 0, sp, 0
    srl     t0, s3, s4
    andi    t0, t0, 1
    beqz    t0, 8f
    F12MUL  s1, 0, sp, 0, s2, 0
    j       3f
8:  COPY    s1, 0, sp, 0, 576
3:  addi    s4, s4, -1
    bgez    s4, 2b
9:  li      a0, 0
    UNWIND_BEGIN_EPILOGUE
    ld      ra, 576(sp)
    UNWIND_RESTORE ra
    ld      s1, 584(sp)
    UNWIND_RESTORE s1
    ld      s2, 592(sp)
    UNWIND_RESTORE s2
    ld      s3, 600(sp)
    UNWIND_RESTORE s3
    ld      s4, 608(sp)
    UNWIND_RESTORE s4
    addi    sp, sp, 624
    UNWIND_FREE 624
    UNWIND_END_EPILOGUE
    ret
END_FUNCTION crypto_bls_fp12_cyclotomic_pow
    .space 6  /* Preserve subsequent linked addresses. */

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
.set SQ_SIZE, 576
LOCAL_FUNCTION crypto_bls_fp12_square
    ENTER   SQ_SIZE, 0
    mv      s1, a1
    mv      s2, a0
    F6MUL   sp, SQ_T, s2, 0, s2, 288
    F6ADD   sp, SQ_A, s2, 0, s2, 288
    C2      crypto_bls_fp6_mul_v, s2, 288, s1, 0
    F6ADD   s1, 288, s2, 0, s1, 0
    F6MUL   s1, 0, sp, SQ_A, s1, 288
    F6SUB   sp, SQ_A, s1, 0, sp, SQ_T
    C2      crypto_bls_fp6_mul_v, sp, SQ_T, s1, 288
    F6SUB   s1, 0, sp, SQ_A, s1, 288
    F6ADD   s1, 288, sp, SQ_T, sp, SQ_T
    .option push
    .option norvc
    addi    a0, zero, 0
    .option pop
    LEAVE   SQ_SIZE, 0
END_FUNCTION crypto_bls_fp12_square

/*
 * crypto_bls_fp12_mul_line(f, line, result) -> status.
 * Multiply a + b w by the sparse line (l + t v) + z v w.
 * The low half adds b z v^2 to a (l + t v) and the high half
 * adds a z v to b (l + t v). Both use the same five Fp2 slots.
 */
.set LM_SIZE, 480
LOCAL_FUNCTION crypto_bls_fp12_mul_line
    ENTER   LM_SIZE, 0
    mv      s1, a2
    mv      s2, a0
    addi    s3, a0, 288
    mv      s4, a1
    /* Low half. */
    C3      crypto_bls_fp2_mul, s2, 0, s4, 0, sp, 0
    C3      crypto_bls_fp2_mul, s2, 96, s4, 96, sp, 96
    C3      crypto_bls_fp2_add, s2, 0, s2, 96, sp, 192
    C3      crypto_bls_fp2_add, s4, 0, s4, 96, sp, 288
    C3      crypto_bls_fp2_mul, sp, 192, sp, 288, sp, 384
    C3      crypto_bls_fp2_sub, sp, 384, sp, 0, sp, 192
    C3      crypto_bls_fp2_sub, sp, 192, sp, 96, sp, 288
    C3      crypto_bls_fp2_mul, s3, 192, s4, 192, sp, 384
    C2      crypto_bls_fp2_mul_nr, sp, 384, sp, 192
    C3      crypto_bls_fp2_add, sp, 288, sp, 192, s1, 96
    C3      crypto_bls_fp2_mul, s2, 192, s4, 96, sp, 192
    C2      crypto_bls_fp2_mul_nr, sp, 192, sp, 288
    C3      crypto_bls_fp2_add, sp, 288, sp, 0, sp, 384
    C3      crypto_bls_fp2_mul, s3, 96, s4, 192, sp, 192
    C2      crypto_bls_fp2_mul_nr, sp, 192, sp, 288
    C3      crypto_bls_fp2_add, sp, 384, sp, 288, s1, 0
    C3      crypto_bls_fp2_mul, s2, 192, s4, 0, sp, 192
    C3      crypto_bls_fp2_add, sp, 192, sp, 96, sp, 288
    C3      crypto_bls_fp2_mul, s3, 0, s4, 192, sp, 384
    C3      crypto_bls_fp2_add, sp, 288, sp, 384, s1, 192
    /* High half. */
    C3      crypto_bls_fp2_mul, s3, 0, s4, 0, sp, 0
    C3      crypto_bls_fp2_mul, s3, 96, s4, 96, sp, 96
    C3      crypto_bls_fp2_add, s3, 0, s3, 96, sp, 192
    C3      crypto_bls_fp2_add, s4, 0, s4, 96, sp, 288
    C3      crypto_bls_fp2_mul, sp, 192, sp, 288, sp, 384
    C3      crypto_bls_fp2_sub, sp, 384, sp, 0, sp, 192
    C3      crypto_bls_fp2_sub, sp, 192, sp, 96, sp, 288
    C3      crypto_bls_fp2_mul, s2, 0, s4, 192, sp, 384
    C3      crypto_bls_fp2_add, sp, 288, sp, 384, s1, 384
    C3      crypto_bls_fp2_mul, s3, 192, s4, 96, sp, 192
    C2      crypto_bls_fp2_mul_nr, sp, 192, sp, 288
    C3      crypto_bls_fp2_add, sp, 288, sp, 0, sp, 384
    C3      crypto_bls_fp2_mul, s2, 192, s4, 192, sp, 192
    C2      crypto_bls_fp2_mul_nr, sp, 192, sp, 288
    C3      crypto_bls_fp2_add, sp, 384, sp, 288, s1, 288
    C3      crypto_bls_fp2_mul, s3, 192, s4, 0, sp, 192
    C3      crypto_bls_fp2_add, sp, 192, sp, 96, sp, 288
    C3      crypto_bls_fp2_mul, s2, 96, s4, 192, sp, 384
    C3      crypto_bls_fp2_add, sp, 288, sp, 384, s1, 480
    .option push
    .option norvc
    addi    a0, zero, 0
    .option pop
    LEAVE   LM_SIZE, 0
END_FUNCTION crypto_bls_fp12_mul_line

/*
 * crypto_bls_miller_double(t, p, line) -> status: the line of millerDouble: with
 * T the G2 point at t and P = (xp, yp) at p, the tangent line at T, valued
 * at P, then T = 2 T with the steps of crypto_bls_g2_double, from the
 * squares the line already has (xx = X^2, Y^2, 3 xx, 2 Y Z). The stack holds 768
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
    addi    sp, sp, -816
    UNWIND_ALLOC 816
    sd      ra, 768(sp)
    UNWIND_SAVE ra, 768
    sd      s1, 776(sp)
    UNWIND_SAVE s1, 776
    sd      s2, 784(sp)
    UNWIND_SAVE s2, 784
    sd      s3, 792(sp)
    UNWIND_SAVE s3, 792
    sd      s4, 800(sp)
    UNWIND_SAVE s4, 800
    UNWIND_END_PROLOGUE
    mv      s2, a0                  # T
    mv      s3, a1                  # P
    mv      s1, a2                  # line
    mv      s4, sp                  # work
    C2      crypto_bls_fp2_square, s2, 0, s4, MD_XX
    C2      crypto_bls_fp2_square, s2, 192, s4, MD_ZZ
    C2      crypto_bls_fp2_square, s2, 96, s4, MD_B
    C3      crypto_bls_fp2_add, s4, MD_XX, s4, MD_XX, s4, MD_D
    C3      crypto_bls_fp2_add, s4, MD_D, s4, MD_XX, s4, MD_A
    C3      crypto_bls_fp2_mul, s4, MD_A, s2, 0, s4, MD_D
    C3      crypto_bls_fp2_add, s4, MD_B, s4, MD_B, s4, MD_T
    C3      crypto_bls_fp2_sub, s4, MD_D, s4, MD_T, s1, 0
    C3      crypto_bls_fp2_mul, s4, MD_A, s4, MD_ZZ, s4, MD_T
    C3      crypto_bls_fp2_mul_fp, s4, MD_T, s3, 0, s4, MD_C
    C2      crypto_bls_fp2_neg, s4, MD_C, s1, 96
    C3      crypto_bls_fp2_add, s2, 96, s2, 96, s4, MD_D
    C3      crypto_bls_fp2_mul, s4, MD_D, s2, 192, s4, MD_Z3
    C3      crypto_bls_fp2_mul, s4, MD_Z3, s4, MD_ZZ, s4, MD_T
    C3      crypto_bls_fp2_mul_fp, s4, MD_T, s3, 48, s1, 192
    IS_ZERO s2, 192, 96                    # T = 2 T as crypto_bls_g2_double does: infinity stays
    beqz    t0, 9f
    C2      crypto_bls_fp2_square, s4, MD_B, s4, MD_C
    C3      crypto_bls_fp2_add, s2, 0, s4, MD_B, s4, MD_D
    C2      crypto_bls_fp2_square, s4, MD_D, s4, MD_T
    C3      crypto_bls_fp2_sub, s4, MD_T, s4, MD_XX, s4, MD_ZZ
    C3      crypto_bls_fp2_sub, s4, MD_ZZ, s4, MD_C, s4, MD_T
    C3      crypto_bls_fp2_add, s4, MD_T, s4, MD_T, s4, MD_D
    C2      crypto_bls_fp2_square, s4, MD_A, s4, MD_XX
    C3      crypto_bls_fp2_add, s4, MD_D, s4, MD_D, s4, MD_T
    C3      crypto_bls_fp2_sub, s4, MD_XX, s4, MD_T, s2, 0
    C3      crypto_bls_fp2_sub, s4, MD_D, s2, 0, s4, MD_T
    C3      crypto_bls_fp2_mul, s4, MD_A, s4, MD_T, s4, MD_ZZ
    C3      crypto_bls_fp2_add, s4, MD_C, s4, MD_C, s4, MD_T
    C3      crypto_bls_fp2_add, s4, MD_T, s4, MD_T, s4, MD_D
    C3      crypto_bls_fp2_add, s4, MD_D, s4, MD_D, s4, MD_T
    C3      crypto_bls_fp2_sub, s4, MD_ZZ, s4, MD_T, s2, 96
    COPY    s2, 192, s4, MD_Z3, 96         # Z' = z3
9:
    li      a0, 0
    UNWIND_BEGIN_EPILOGUE
    ld      ra, 768(sp)
    UNWIND_RESTORE ra
    ld      s1, 776(sp)
    UNWIND_RESTORE s1
    ld      s2, 784(sp)
    UNWIND_RESTORE s2
    ld      s3, 792(sp)
    UNWIND_RESTORE s3
    ld      s4, 800(sp)
    UNWIND_RESTORE s4
    addi    sp, sp, 816
    UNWIND_FREE 816
    ret
    UNWIND_END_EPILOGUE
END_FUNCTION crypto_bls_miller_double

/*
 * crypto_bls_miller_add(t, q, p, line) -> status: the line of millerAdd: with
 * Q = (xq, yq) at q, the line through T and Q, valued at P, then T = T + Q.
 * The 672-byte stack area holds Q in Jacobian coordinates and temporaries.
 */
.set MA_ZZ, 288
.set MA_N, 384
.set MA_D, 480
.set MA_U, 576
LOCAL_FUNCTION crypto_bls_miller_add
    addi    sp, sp, -720
    UNWIND_ALLOC 720
    sd      ra, 672(sp)
    UNWIND_SAVE ra, 672
    sd      s1, 680(sp)
    UNWIND_SAVE s1, 680
    sd      s2, 688(sp)
    UNWIND_SAVE s2, 688
    sd      s3, 696(sp)
    UNWIND_SAVE s3, 696
    sd      s4, 704(sp)
    UNWIND_SAVE s4, 704
    sd      s5, 712(sp)
    UNWIND_SAVE s5, 712
    UNWIND_END_PROLOGUE
    mv      s2, a0                  # T
    mv      s3, a1                  # Q
    mv      s4, a2                  # P
    mv      s1, a3                  # line
    mv      s5, sp                  # work
    C2      crypto_bls_fp2_square, s2, 192, s5, MA_ZZ
    C3      crypto_bls_fp2_mul, s3, 96, s5, MA_ZZ, s5, MA_U
    C3      crypto_bls_fp2_mul, s5, MA_U, s2, 192, s5, 0
    C3      crypto_bls_fp2_sub, s5, 0, s2, 96, s5, MA_N
    C3      crypto_bls_fp2_mul, s3, 0, s5, MA_ZZ, s5, MA_U
    C3      crypto_bls_fp2_sub, s5, MA_U, s2, 0, s5, 0
    C3      crypto_bls_fp2_mul, s5, 0, s2, 192, s5, MA_D
    C3      crypto_bls_fp2_mul, s5, MA_N, s3, 0, s5, 0
    C3      crypto_bls_fp2_mul, s5, MA_D, s3, 96, s5, MA_U
    C3      crypto_bls_fp2_sub, s5, 0, s5, MA_U, s1, 0
    C3      crypto_bls_fp2_mul_fp, s5, MA_N, s4, 0, s5, 96
    C2      crypto_bls_fp2_neg, s5, 96, s1, 96
    C3      crypto_bls_fp2_mul_fp, s5, MA_D, s4, 48, s1, 192
    /* Form Q in work[0..288) and copy T to work[288..576). */
    mv      a0, s5
    mv      a1, s3
    li      a2, 24
82: ld      a3, 0(a1)
    sd      a3, 0(a0)
    addi    a1, a1, 8
    addi    a0, a0, 8
    addi    a2, a2, -1
    bnez    a2, 82b
    lla     a1, 900f
    addi    a1, a1, BLS_FP_RECORD_ONE
    li      a2, 6
82: ld      a3, 0(a1)
    sd      a3, 0(a0)
    sd      zero, 48(a0)
    addi    a1, a1, 8
    addi    a0, a0, 8
    addi    a2, a2, -1
    bnez    a2, 82b
    addi    a0, a0, 48
    mv      a1, s2
    li      a2, 36
82: ld      a3, 0(a1)
    sd      a3, 0(a0)
    addi    a1, a1, 8
    addi    a0, a0, 8
    addi    a2, a2, -1
    bnez    a2, 82b
    C3      crypto_bls_g2_add, s5, 288, s5, 0, s2, 0
    li      a0, 0
    UNWIND_BEGIN_EPILOGUE
    ld      ra, 672(sp)
    UNWIND_RESTORE ra
    ld      s1, 680(sp)
    UNWIND_RESTORE s1
    ld      s2, 688(sp)
    UNWIND_RESTORE s2
    ld      s3, 696(sp)
    UNWIND_RESTORE s3
    ld      s4, 704(sp)
    UNWIND_RESTORE s4
    ld      s5, 712(sp)
    UNWIND_RESTORE s5
    addi    sp, sp, 720
    UNWIND_FREE 720
    ret
    UNWIND_END_EPILOGUE
END_FUNCTION crypto_bls_miller_add
/* Keep subsequent linked entry addresses stable. */
.space 22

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
    ENTER   0
    mv      s1, a0                          # f
    mv      s2, a1                          # the pairs
    mv      s3, a2                          # count
    mv      s4, a3                          # work
    mv      s7, s2                          # T_i = (xq, yq, 1)
    mv      s8, s3
0:  COPY    s7, 288, s7, 0, 192
    SET_ONE s7, 480
    ZERO    s7, 528, 48
    addi    s7, s7, 576
    addi    s8, s8, -1
    bnez    s8, 0b
    SET_ONE s1, 0                           # f = 1
    ZERO    s1, 48, 528
    lla     t0, 927f
    ld      s5, 0(t0)                       # |x|
    li      s6, 62                          # bits 62 to 0; bit 63 is the top bit
1:  li      t0, 62
    beq     s6, t0, 2f
    /* Use the idle step workspace for the disjoint square result. */
    C2      crypto_bls_fp12_square, s1, 0, s4, 0
    COPY    s1, 0, s4, 0, 576
2:  li      s9, 0                           # double pass, then optional add pass
7:  mv      s7, s2
    mv      s8, s3
3:  addi    a0, s7, 288
    bnez    s9, 4f
    addi    a1, s7, 192
    mv      a2, s4
    call    crypto_bls_miller_double
    j       8f
4:  mv      a1, s7
    addi    a2, s7, 192
    mv      a3, s4
    call    crypto_bls_miller_add
8:  C3      crypto_bls_fp12_mul_line, s1, 0, s4, ML_LINE, s4, ML_STEP
    COPY    s1, 0, s4, ML_STEP, 576
    addi    s7, s7, 576
    addi    s8, s8, -1
    bnez    s8, 3b
    bnez    s9, 5f
    srl     s9, s5, s6
    andi    s9, s9, 1
    bnez    s9, 7b
5:  addi    s6, s6, -1
    bltz    s6, 6f
    j       1b
6:  LEAVE   0
END_FUNCTION crypto_bls_miller_loop
/* Preserve the following aligned entry after shortening both argument lists. */
.space 16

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
    ENTER   0
    ld      t0, 0(a1)
    li      t1, CRYPTO_BLS_FE_SIZE
    bgeu    t0, t1, 1f
    li      a0, CRYPTO_BUFFER_TOO_SMALL
    j       2f
1:  mv      s1, a2
    mv      s2, a0
    addi    s3, a1, 8
    lla     s4, 927f                        # |x|, |x| + 1, (|x| + 1) / 3
    C2      crypto_bls_fp12_inverse, s2, 0, s3, FE_T # t = conj(f) / f
    C2      crypto_bls_fp12_conjugate, s2, 0, s3, FE_A
    F12MUL  s3, FE_B, s3, FE_A, s3, FE_T
    C2      crypto_bls_fp12_frobenius, s3, FE_B, s3, FE_A # m = frob(frob(t)) t
    C2      crypto_bls_fp12_frobenius, s3, FE_A, s3, FE_T
    F12MUL  s3, FE_M, s3, FE_T, s3, FE_B
    C3      crypto_bls_fp12_cyclotomic_pow, s3, FE_M, s4, 16, s3, FE_T # a = (m^((|x| + 1) / 3))^(|x| + 1)
    C3      crypto_bls_fp12_cyclotomic_pow, s3, FE_T, s4, 8, s3, FE_A
    C3      crypto_bls_fp12_cyclotomic_pow, s3, FE_A, s4, 0, s3, FE_T # b = frob(a) conj(a^|x|)
    C2      crypto_bls_fp12_conjugate, s3, FE_T, s3, FE_B
    C2      crypto_bls_fp12_frobenius, s3, FE_A, s3, FE_T
    F12MUL  s3, FE_A, s3, FE_T, s3, FE_B
    C3      crypto_bls_fp12_cyclotomic_pow, s3, FE_A, s4, 0, s3, FE_T # c = (b^|x|)^|x| frob(frob(b)) conj(b)
    C3      crypto_bls_fp12_cyclotomic_pow, s3, FE_T, s4, 0, s3, FE_B
    C2      crypto_bls_fp12_frobenius, s3, FE_A, s3, FE_T
    C2      crypto_bls_fp12_frobenius, s3, FE_T, s3, FE_C
    F12MUL  s3, FE_T, s3, FE_B, s3, FE_C
    C2      crypto_bls_fp12_conjugate, s3, FE_A, s3, FE_B
    F12MUL  s3, FE_A, s3, FE_T, s3, FE_B
    F12MUL  s1, 0, s3, FE_A, s3, FE_M       # c m
2:  LEAVE   0
END_FUNCTION crypto_bls_final_exponentiation
    .space 124  /* Preserve subsequent linked addresses. */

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
# The group of s6 pairs: acc = acc conj(their product); s6 = 0.
.macro PC_FLUSH
    ADDR    a0, s2, PC_F
    ADDR    a1, s2, PC_E
    mv      a2, s6
    ADDR    a3, s2, PC_ML
    call    crypto_bls_miller_loop
    /* The Miller loop has finished reading the affine entries in PC_E. */
    C2      crypto_bls_fp12_conjugate, s2, PC_F, s2, PC_E
    F12MUL  s2, PC_F, s2, PC_ACC, s2, PC_E
    COPY    s2, 0, s2, PC_F, 576
    li      s6, 0
.endm
LOCAL_FUNCTION crypto_bls_pairing_check
    ENTER   0
    mv      s1, a0
    mv      s2, a1                          # work
    mv      s3, a2                          # valid
    ld      s4, 0(s1)                       # count
    addi    s5, s1, 8                       # the first pair
    li      s6, 0                           # pairs in the group
    SET_ONE s2, PC_ACC
    ZERO    s2, PC_ACC + 48, 528
    bnez    s4, 1f
    j       5f
1:  IS_ZERO s5, 96, 48                      # skip a point at infinity
    beqz    t0, 2f
    IS_ZERO s5, 144 + 192, 96
    beqz    t0, 2f
    li      t0, 576                         # the entry: Q, then P
    mul     s7, s6, t0
    add     s7, s7, s2
    ADDR    s7, s7, PC_E
    C2      crypto_bls_g2_affine, s5, 144, s7, 0
    C2      crypto_bls_g1_affine, s5, 0, s7, 192
    addi    s6, s6, 1
2:  addi    s5, s5, 432
    addi    s4, s4, -1
    beqz    s4, 3f
    li      t0, PC_GROUP
    bne     s6, t0, 1b
3:  beqz    s6, 5f
    PC_FLUSH
    bnez    s4, 1b
5:  li      t0, CRYPTO_BLS_FE_SIZE
    sd      t0, PC_FE(s2)
    C3      crypto_bls_final_exponentiation, s2, PC_ACC, s2, PC_FE, s2, PC_R
    lla     t1, 900f                        # is it 1?
    addi    t1, t1, BLS_FP_RECORD_ONE
    EQUAL   s2, PC_R, t1, 0, 48
    bnez    t0, 6f
    IS_ZERO s2, PC_R + 48, 528
6:  seqz    t0, t0
    sd      t0, 0(s3)
    LEAVE   0
END_FUNCTION crypto_bls_pairing_check
    .space 4  /* Preserve subsequent linked addresses. */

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
.set CV_SIZE, 16
LOCAL_FUNCTION crypto_bls_core_verify
    ENTER   CV_SIZE
    mv      s1, a0                          # public_key
    mv      s2, a1                          # message
    mv      s3, a2                          # signature
    mv      s4, a3                          # work
    mv      s5, a4                          # valid
    sd      zero, 0(s5)
    mv      a0, s3                          # R: decompress, subgroup check
    ADDR    a1, s4, CV_G2A
    call    crypto_bls_g2_uncompress
    bnez    a0, 9f
    C2      crypto_bls_g2_in_subgroup, s4, CV_G2A, sp, CV_V
    ld      t0, CV_V(sp)
    beqz    t0, 9f
    mv      a0, s1                          # PK: KeyValidate
    # CV_G2B holds the key until G1 negation writes CV_G1B.
    ADDR    a1, s4, CV_G2B
    call    crypto_bls_key_validate_point
    bnez    a0, 9f
    G2      crypto_bls_g1_neg, s4, CV_G2B, s4, CV_G1B
    mv      a0, s2                          # Q = H(message)
    lla     a1, 931f
    ADDR    a2, s4, CV_AREA
    ADDR    a3, s4, CV_G2B
    call    crypto_bls_hash_to_g2_point
    bnez    a0, 9f
    lla     t0, 904f                        # P: the generator of G1
    COPY    s4, CV_G1A, t0, 0, 96
    SET_ONE s4, CV_G1A + 96
    li      t0, 2
    sd      t0, CV_PAIRS(s4)
    mv      a0, s4
    ADDR    a1, s4, CV_AREA
    mv      a2, s5
    call    crypto_bls_pairing_check
9:  LEAVE   CV_SIZE
END_FUNCTION crypto_bls_core_verify

/* Branch to label when the scratch at rs is smaller than CRYPTO_BLS_SCRATCH + count of the message at rm. Uses t0, t1. */
.macro SCRATCH_CHECK rs, rm, label
    ld      t0, CRYPTO_BYTES_COUNT(\rm)
    li      t1, CRYPTO_BLS_SCRATCH
    add     t0, t0, t1
    ld      t1, 0(\rs)
    bltu    t1, t0, \label
.endm

/* crypto_bls_verify(public_key, message, signature, scratch, valid) -> status: verify. */
FUNCTION crypto_bls_verify
    ENTER   0
    SCRATCH_CHECK a3, a1, 8f
    ADDR    a3, a3, 8
    call    crypto_bls_core_verify
    li      a0, CRYPTO_OK
    LEAVE   0
8:  li      a0, CRYPTO_BUFFER_TOO_SMALL
    LEAVE   0
END_FUNCTION crypto_bls_verify

/*
 * crypto_bls_fast_verify(public_keys, message, signature, work, valid):
 * fastAggregateVerify: 0 for an empty list or a key that fails KeyValidate,
 * else crypto_bls_core_verify of the compressed sum of the keys. Keep the sum
 * and its encoding on the stack so the encoded key is disjoint from the
 * entire writable work range passed to crypto_bls_core_verify.
 */
.set FV_FRAME, 192
.set FV_P, -FV_FRAME
.set FV_K, FV_P + 144
LOCAL_FUNCTION crypto_bls_fast_verify
    ENTER   FV_FRAME
    mv      s1, a0
    mv      s2, a1
    mv      s3, a2
    mv      s4, a3
    mv      s5, a4
    sd      zero, 0(s5)
    addi    s6, sp, FV_FRAME             # base of the saved registers
    mv      a0, s1
    ADDR    a1, s6, FV_P
    call    crypto_bls_aggregate_keys
    bnez    a0, 9f
    G2      crypto_bls_g1_compress, s6, FV_P, s6, FV_K
    ADDR    a0, s6, FV_K
    mv      a1, s2
    mv      a2, s3
    mv      a3, s4
    mv      a4, s5
    call    crypto_bls_core_verify
9:  LEAVE   FV_FRAME
END_FUNCTION crypto_bls_fast_verify

/* crypto_bls_fast_aggregate_verify(public_keys, message, signature, scratch, valid) -> status: fastAggregateVerify. */
FUNCTION crypto_bls_fast_aggregate_verify
    ENTER   0
    SCRATCH_CHECK a3, a1, 8f
    ADDR    a3, a3, 8
    call    crypto_bls_fast_verify
    li      a0, CRYPTO_OK
    LEAVE   0
8:  li      a0, CRYPTO_BUFFER_TOO_SMALL
    LEAVE   0
END_FUNCTION crypto_bls_fast_aggregate_verify

/*
 * crypto_bls_eth_fast_aggregate_verify(public_keys, message, signature,
 * scratch, valid) -> status: ethFastAggregateVerify.
 */
FUNCTION crypto_bls_eth_fast_aggregate_verify
    ENTER   0
    SCRATCH_CHECK a3, a1, 8f
    ld      t0, CRYPTO_BLS_LIST_COUNT(a0)
    beqz    t0, 1f
    ADDR    a3, a3, 8
    call    crypto_bls_fast_verify
    li      a0, CRYPTO_OK
    LEAVE   0
1:  lbu     t0, 0(a2)                       # no key: 1 exactly for 0xC0 then 95 zero bytes
    xori    t2, t0, 0xC0
    # As in G2 decompression, skip byte zero and combine bytes 1 through 7
    # from two aligned words before checking the remaining doublewords.
    .option push
    .option norvc
    lwu     t0, 0(a2)
    srli    t0, t0, 8
    lwu     t1, 4(a2)
    slli    t1, t1, 24
    or      t0, t0, t1
    .irp i, 8, 16, 24, 32, 40, 48, 56, 64, 72, 80, 88
    ld      t1, \i(a2)
    or      t0, t0, t1
    .endr
    .option pop
    or      t0, t0, t2
    seqz    t0, t0
    sd      t0, 0(a4)
    li      a0, CRYPTO_OK
    LEAVE   0
8:  li      a0, CRYPTO_BUFFER_TOO_SMALL
    LEAVE   0
END_FUNCTION crypto_bls_eth_fast_aggregate_verify

/*
 * crypto_bls_core_verify_point(point, message, signature, work, valid):
 * crypto_bls_core_verify with the key as a point of G1 that is not the point
 * at infinity: the u64 1 when the signature decompresses into G2 and
 * e(P, R) e(-point, H(message)) = 1, else 0. work as for crypto_bls_core_verify.
 */
LOCAL_FUNCTION crypto_bls_core_verify_point
    ENTER   CV_SIZE
    mv      s1, a0                          # point
    mv      s2, a1                          # message
    mv      s3, a2                          # signature
    mv      s4, a3                          # work
    mv      s5, a4                          # valid
    sd      zero, 0(s5)
    mv      a0, s3                          # R: decompress, subgroup check
    ADDR    a1, s4, CV_G2A
    call    crypto_bls_g2_uncompress
    bnez    a0, 9f
    C2      crypto_bls_g2_in_subgroup, s4, CV_G2A, sp, CV_V
    ld      t0, CV_V(sp)
    beqz    t0, 9f
    COPY    s4, CV_G2B, s1, 0, 144          # stage the key before hashing
    G2      crypto_bls_g1_neg, s4, CV_G2B, s4, CV_G1B
    mv      a0, s2                          # Q = H(message)
    lla     a1, 931f
    ADDR    a2, s4, CV_AREA
    ADDR    a3, s4, CV_G2B
    call    crypto_bls_hash_to_g2_point
    bnez    a0, 9f
    lla     t0, 904f                        # P: the generator of G1
    COPY    s4, CV_G1A, t0, 0, 96
    SET_ONE s4, CV_G1A + 96
    li      t0, 2
    sd      t0, CV_PAIRS(s4)
    mv      a0, s4
    ADDR    a1, s4, CV_AREA
    mv      a2, s5
    call    crypto_bls_pairing_check
9:  LEAVE   CV_SIZE
END_FUNCTION crypto_bls_core_verify_point

/*
 * crypto_bls_fast_aggregate_verify_cached(keys, indices, cache, message,
 * signature, scratch, valid) -> status: fastAggregateVerify of the keys at
 * the indices, each key checked once through its cache entry.
 * s1 keys, s2 the next index, s3 cache, s4 message, s5 signature, s6 work,
 * s7 valid, s8 indices left, s9 key i, s10 entry i, s11 a status.
 * Stack: the sum (G1Point) at 0, a point (G1Point) at 144.
 */
.set FC_ACC, 0
.set FC_P, 144
.set FC_SIZE, 288
FUNCTION crypto_bls_fast_aggregate_verify_cached
    ENTER   FC_SIZE
    SCRATCH_CHECK a5, a3, 8f
    mv      s1, a0
    mv      s3, a2
    mv      s4, a3
    mv      s5, a4
    addi    s6, a5, 8
    mv      s7, a6
    sd      zero, 0(s7)
    ld      t0, CRYPTO_BLS_LIST_OFFSET(a1)
    ld      s8, CRYPTO_BLS_LIST_COUNT(a1)
    beqz    s8, 9f                          # no index: 0
    add     s2, a1, t0
    SET_ONE sp, FC_ACC                      # the sum: the point at infinity
    SET_ONE sp, FC_ACC + 48
    ZERO    sp, FC_ACC + 96, 48
1:  ld      t0, 0(s2)                       # index i
    addi    s2, s2, 8
    ld      t1, CRYPTO_BLS_CACHE_COUNT(s3)
    bgeu    t0, t1, 9f                      # at or past count: 0
    ld      t1, CRYPTO_BLS_CACHE_KEY_STRIDE(s3)
    mul     s9, t0, t1
    add     s9, s9, s1
    li      t1, CRYPTO_BLS_ENTRY_BYTES
    mul     s10, t0, t1
    ld      t1, CRYPTO_BLS_CACHE_OFFSET(s3)
    add     s10, s10, t1
    add     s10, s10, s3
    ld      t0, CRYPTO_BLS_ENTRY_STATUS(s10)
    beqz    t0, 3f                          # empty: check the key
    EQUAL   s10, CRYPTO_BLS_ENTRY_KEY, s9, 0, 48
    bnez    t0, 3f                          # the entry of another key: check this one
    ld      t0, CRYPTO_BLS_ENTRY_STATUS(s10)
    li      t1, 2
    beq     t0, t1, 9f                      # a key that fails KeyValidate: 0
    j       4f
3:  mv      a0, s9                          # KeyValidate, then the entry
    ADDR    a1, sp, FC_P
    call    crypto_bls_key_validate_point
    mv      s11, a0
    COPY    s10, CRYPTO_BLS_ENTRY_KEY, s9, 0, 48
    bnez    s11, 32f
    COPY    s10, CRYPTO_BLS_ENTRY_POINT, sp, FC_P, 96
    li      t0, 1
    sd      t0, CRYPTO_BLS_ENTRY_STATUS(s10)
    j       4f
32: li      t0, 2
    sd      t0, CRYPTO_BLS_ENTRY_STATUS(s10)
    j       9f
4:  C3      crypto_bls_g1_add_affine, sp, FC_ACC, s10, CRYPTO_BLS_ENTRY_POINT, sp, FC_P  # the affine point
    addi    a2, sp, FC_P
    mv      a3, sp
    addi    a4, sp, 144
91: ld      a5, 0(a2)
    sd      a5, 0(a3)
    addi    a2, a2, 8
    addi    a3, a3, 8
    bne     a3, a4, 91b
    addi    s8, s8, -1
    bnez    s8, 1b
    IS_ZERO sp, FC_ACC + 96, 48             # the sum at infinity: 0
    beqz    t0, 9f
    ADDR    a0, sp, FC_ACC
    mv      a1, s4
    mv      a2, s5
    mv      a3, s6
    mv      a4, s7
    call    crypto_bls_core_verify_point
9:  li      a0, CRYPTO_OK
90: LEAVE   FC_SIZE
8:  li      a0, CRYPTO_BUFFER_TOO_SMALL
    j       90b
END_FUNCTION crypto_bls_fast_aggregate_verify_cached
    .fill 5, 2, 0x0001  /* retain the following code offsets */

/*
 * crypto_bls_key_cache_fill(keys, &first, &count, cache) -> status: the entries of
 * the indices first to first + count - 1 below count of cache, each written as
 * crypto_bls_fast_aggregate_verify_cached writes it. s1 keys, s2 the index,
 * s3 cache, s4 the end, s9 key i, s10 entry i, s11 a status. Stack: a point
 * (G1Point) at 0.
 */
.set KF_P, 0
.set KF_SIZE, 144
FUNCTION crypto_bls_key_cache_fill
    ENTER   KF_SIZE
    mv      s1, a0
    ld      s2, 0(a1)
    ld      a2, 0(a2)
    mv      s3, a3
    ld      t0, CRYPTO_BLS_CACHE_COUNT(s3)
    add     s4, s2, a2                      # the end: first + count, at most count of cache
    bltu    s4, s2, 1f
    bleu    s4, t0, 2f
1:  mv      s4, t0
2:  bgeu    s2, s4, 9f
    ld      t1, CRYPTO_BLS_CACHE_KEY_STRIDE(s3)
    mul     s9, s2, t1
    add     s9, s9, s1
    li      t1, CRYPTO_BLS_ENTRY_BYTES
    mul     s10, s2, t1
    ld      t1, CRYPTO_BLS_CACHE_OFFSET(s3)
    add     s10, s10, t1
    add     s10, s10, s3
    ld      t0, CRYPTO_BLS_ENTRY_STATUS(s10)
    beqz    t0, 3f                          # empty: check the key
    EQUAL   s10, CRYPTO_BLS_ENTRY_KEY, s9, 0, 48
    beqz    t0, 4f                          # the entry of this key stays
3:  mv      a0, s9                          # KeyValidate, then the entry
    ADDR    a1, sp, KF_P
    call    crypto_bls_key_validate_point
    mv      s11, a0
    COPY    s10, CRYPTO_BLS_ENTRY_KEY, s9, 0, 48
    bnez    s11, 32f
    COPY    s10, CRYPTO_BLS_ENTRY_POINT, sp, KF_P, 96
    li      t0, 1
    sd      t0, CRYPTO_BLS_ENTRY_STATUS(s10)
    j       4f
32: li      t0, 2
    sd      t0, CRYPTO_BLS_ENTRY_STATUS(s10)
4:  addi    s2, s2, 1
    j       2b
9:  li      a0, CRYPTO_OK
    LEAVE   KF_SIZE
END_FUNCTION crypto_bls_key_cache_fill


/* ---------------------------------------------------------------- Fr (Bls/Fr.lean), for KZG */

.macro RMUL ra, oa, rb, ob, rc, oc
    C3      crypto_kzg_fr_mul, \rb, \ob, \rc, \oc, \ra, \oa
.endm

/* The Fr element 1 (Montgomery form) at rd + od. Uses t2 to t6. */
.macro SET_FR_ONE rd, od, pool=940f
    lla     t4, \pool
    addi    t4, t4, KZG_FR_RECORD_ONE
    ADDR    t5, \rd, \od
    li      t2, 4
81: ld      t3, 0(t4)
    sd      t3, 0(t5)
    addi    t4, t4, 8
    addi    t5, t5, 8
    addi    t2, t2, -1
    bnez    t2, 81b
.endm

/* The point at infinity of G1, (1, 1, 0), at rd + od. Uses t2 to t6. */
.macro G1_ZERO rd, od
    SET_ONE \rd, \od
    SET_ONE \rd, \od + 48
    ZERO    \rd, \od + 96, 48
.endm

/*
 * crypto_kzg_fr_mul(a, b, result): a * b / 2^256 mod r, for a < 2^256 and
 * b < r (CIOS). Disjoint result; returns CRYPTO_OK. a a3 to a6, T t0 to t3 then s1 and
 * s2, b_i t6, q s3, product s4 and s5, carry s6, r record s7.
 */
LOCAL_FUNCTION crypto_kzg_fr_mul
    addi    sp, sp, -80
    UNWIND_ALLOC 80
    sd      s0, 0(sp)
    UNWIND_SAVE s0, 0
    sd      s1, 8(sp)
    UNWIND_SAVE s1, 8
    sd      s2, 16(sp)
    UNWIND_SAVE s2, 16
    sd      s3, 24(sp)
    UNWIND_SAVE s3, 24
    sd      s4, 32(sp)
    UNWIND_SAVE s4, 32
    sd      s5, 40(sp)
    UNWIND_SAVE s5, 40
    sd      s6, 48(sp)
    UNWIND_SAVE s6, 48
    sd      s7, 56(sp)
    UNWIND_SAVE s7, 56
    sd      s8, 64(sp)
    UNWIND_SAVE s8, 64
    UNWIND_END_PROLOGUE
    ld      a3, 0(a0)
    ld      a4, 8(a0)
    ld      a5, 16(a0)
    ld      a6, 24(a0)
    lla     s7, 940f
    li      t0, 0
    li      t1, 0
    li      t2, 0
    li      t3, 0
    li      s1, 0
    .irp off, 0, 8, 16, 24
    ld      t6, \off(a1)                    # T += a * b_i
    li      s6, 0
    MAC     t0, a3
    MAC     t1, a4
    MAC     t2, a5
    MAC     t3, a6
    add     s1, s1, s6
    sltu    s2, s1, s6
    ld      s3, KZG_FR_RECORD_INVERSE(s7)
    mul     s3, t0, s3                      # q = T0 * -r^-1 mod 2^64
    li      s6, 0                           # T = (T + q * r) / 2^64
    MACQ    t0, 0
    MACQ    t1, 8
    MACQ    t2, 16
    MACQ    t3, 24
    add     s1, s1, s6
    sltu    s4, s1, s6
    add     s2, s2, s4
    mv      t0, t1
    mv      t1, t2
    mv      t2, t3
    mv      t3, s1
    mv      s1, s2
    .endr
    li      s4, 0                           # T - r when T >= r: borrow s4
    SUBP    a3, t0, 0
    SUBP    a4, t1, 8
    SUBP    a5, t2, 16
    SUBP    a6, t3, 24
    sltu    s5, s1, s4                      # mask s5: all ones when T >= r
    addi    s5, s5, -1
    PICK    t0, a3
    PICK    t1, a4
    PICK    t2, a5
    PICK    t3, a6
    sd      t0, 0(a2)
    sd      t1, 8(a2)
    sd      t2, 16(a2)
    sd      t3, 24(a2)
    UNWIND_BEGIN_EPILOGUE
    li      a0, CRYPTO_OK
    ld      s1, 8(sp)
    UNWIND_RESTORE s1
    ld      s2, 16(sp)
    UNWIND_RESTORE s2
    ld      s3, 24(sp)
    UNWIND_RESTORE s3
    ld      s4, 32(sp)
    UNWIND_RESTORE s4
    ld      s5, 40(sp)
    UNWIND_RESTORE s5
    ld      s6, 48(sp)
    UNWIND_RESTORE s6
    ld      s7, 56(sp)
    UNWIND_RESTORE s7
    ld      s8, 64(sp)
    UNWIND_RESTORE s8
    addi    sp, sp, 80
    UNWIND_FREE 80
    UNWIND_END_EPILOGUE
    ret
END_FUNCTION crypto_kzg_fr_mul

/* crypto_kzg_fr_add(a, b, result): a + b mod r for a, b < r. Disjoint result; returns CRYPTO_OK. */
LOCAL_FUNCTION crypto_kzg_fr_add
    UNWIND_END_PROLOGUE
    li      t2, 0                           # the sum in a3 to a6, carry t2
    ld      a3, 0(a0)
    ld      t1, 0(a1)
    ADDCARRY a3, t1, t2, t3
    ld      a4, 8(a0)
    ld      t1, 8(a1)
    ADDCARRY a4, t1, t2, t3
    ld      a5, 16(a0)
    ld      t1, 16(a1)
    ADDCARRY a5, t1, t2, t3
    ld      a6, 24(a0)
    ld      t1, 24(a1)
    ADDCARRY a6, t1, t2, t3
    lla     a0, 940f                        # the borrow of the sum - r, in t4
    li      t4, 0
    ld      t1, 0(a0)
    BORROWOF a3, t1, t4, t3, t5
    ld      t1, 8(a0)
    BORROWOF a4, t1, t4, t3, t5
    ld      t1, 16(a0)
    BORROWOF a5, t1, t4, t3, t5
    ld      t1, 24(a0)
    BORROWOF a6, t1, t4, t3, t5
    xori    t4, t4, 1                       # mask t2: all ones on a carry or no borrow
    or      t2, t2, t4
    neg     t2, t2
    li      t4, 0                           # the sum - (r and mask)
    ld      t1, 0(a0)
    and     t1, t1, t2
    SUBBORROW a3, t1, t4, t3, t5
    ld      t1, 8(a0)
    and     t1, t1, t2
    SUBBORROW a4, t1, t4, t3, t5
    ld      t1, 16(a0)
    and     t1, t1, t2
    SUBBORROW a5, t1, t4, t3, t5
    ld      t1, 24(a0)
    and     t1, t1, t2
    sub     a6, a6, t1
    sub     a6, a6, t4                 # the final borrow is unused
    sd      a3, 0(a2)
    sd      a4, 8(a2)
    sd      a5, 16(a2)
    sd      a6, 24(a2)
    li      a0, CRYPTO_OK
    ret
END_FUNCTION crypto_kzg_fr_add
    .2byte 0x0001                         # pinned upper halfword of the compressed RET fetch

/* crypto_kzg_fr_sub(a, b, result): a - b mod r for a, b < r. Disjoint result; returns CRYPTO_OK. */
LOCAL_FUNCTION crypto_kzg_fr_sub
    UNWIND_END_PROLOGUE
    li      t2, 0                           # the difference in a3 to a6, borrow t2
    ld      a3, 0(a0)
    ld      t1, 0(a1)
    SUBBORROW a3, t1, t2, t3, t5
    ld      a4, 8(a0)
    ld      t1, 8(a1)
    SUBBORROW a4, t1, t2, t3, t5
    ld      a5, 16(a0)
    ld      t1, 16(a1)
    SUBBORROW a5, t1, t2, t3, t5
    ld      a6, 24(a0)
    ld      t1, 24(a1)
    SUBBORROW a6, t1, t2, t3, t5
    neg     t2, t2                          # all ones on a borrow
    lla     a1, 940f                        # + (r and mask)
    li      t4, 0
    ld      t1, 0(a1)
    and     t1, t1, t2
    ADDCARRY a3, t1, t4, t3
    ld      t1, 8(a1)
    and     t1, t1, t2
    ADDCARRY a4, t1, t4, t3
    ld      t1, 16(a1)
    and     t1, t1, t2
    ADDCARRY a5, t1, t4, t3
    ld      t1, 24(a1)
    and     t1, t1, t2
    ADDCARRY a6, t1, t4, t3
    sd      a3, 0(a2)
    sd      a4, 8(a2)
    sd      a5, 16(a2)
    sd      a6, 24(a2)
    li      a0, CRYPTO_OK
    ret
END_FUNCTION crypto_kzg_fr_sub

/* crypto_kzg_fr_neg(a, result): -a mod r, for a < r; 0 stays 0. Disjoint buffers. Returns status 0. */
LOCAL_FUNCTION crypto_kzg_fr_neg
    UNWIND_END_PROLOGUE
    ld      a3, 0(a0)
    ld      a4, 8(a0)
    ld      a5, 16(a0)
    ld      a2, 24(a0)
    or      t1, a3, a4
    or      t1, t1, a5
    or      t1, t1, a2
    snez    t1, t1                          # mask t1: all ones when a != 0
    neg     t1, t1
    lla     a6, 940f                        # (r - a) and mask
    li      t2, 0
    ld      t3, 0(a6)
    SUBBORROW t3, a3, t2, t4, t5
    and     t3, t3, t1
    sd      t3, 0(a1)
    ld      t3, 8(a6)
    SUBBORROW t3, a4, t2, t4, t5
    and     t3, t3, t1
    sd      t3, 8(a1)
    ld      t3, 16(a6)
    SUBBORROW t3, a5, t2, t4, t5
    and     t3, t3, t1
    sd      t3, 16(a1)
    ld      t3, 24(a6)
    SUBBORROW t3, a2, t2, t4, t5
    and     t3, t3, t1
    sd      t3, 24(a1)
    li      a0, 0
    ret
END_FUNCTION crypto_kzg_fr_neg

/*
 * crypto_kzg_fr_pow(base, exponent, result) -> status: base^e, with e the
 * 4 little-endian limbs at exponent, a public value. Returns zero.
 */
.set RW_ACC, 0
.set RW_BASE, 32
.set RW_TMP, 64
.set RW_SIZE, 96
LOCAL_FUNCTION crypto_kzg_fr_pow
    ENTER   RW_SIZE
    mv      s1, a2
    mv      s2, a1
    COPY    sp, RW_BASE, a0, 0, 32
    SET_FR_ONE sp, RW_ACC
    li      s3, 255                         # bit index
1:  BIT     s2, s3                          # skip the zero bits above the top set bit
    bnez    t0, 2f
    addi    s3, s3, -1
    bgez    s3, 1b
    j       4f
2:  RMUL    sp, RW_TMP, sp, RW_ACC, sp, RW_ACC
    BIT     s2, s3
    beqz    t0, 5f
    RMUL    sp, RW_ACC, sp, RW_TMP, sp, RW_BASE
    j       3f
5:  COPY    sp, RW_ACC, sp, RW_TMP, 32
3:  addi    s3, s3, -1
    bgez    s3, 2b
4:  COPY    s1, 0, sp, RW_ACC, 32
    li      a0, 0
    LEAVE   RW_SIZE
END_FUNCTION crypto_kzg_fr_pow

/* Input-first inverse of a canonical Montgomery Fr value, including zero. */
LOCAL_FUNCTION crypto_kzg_fr_inverse, 1
    UNWIND_END_PROLOGUE
    mv      a2, a1
    lla     a1, 941f
    j       crypto_kzg_fr_pow
END_FUNCTION crypto_kzg_fr_inverse

/* Keep the linked Fr encoders at their checked displacement. */
    .org    crypto_kzg_fr_pow + 0x164

/*
 * crypto_kzg_fr_from_bytes(bytes, result) -> status: the 32 big-endian bytes
 * as an element of Fr (Fr.fromBytesBE, bytesToBlsField).
 * CRYPTO_INVALID_ENCODING when the number is r or more; nothing is written.
 */
LOCAL_FUNCTION crypto_kzg_fr_from_bytes
    ENTER   32
    mv      s1, a1
    LOAD_BE64 a2, a0, 24, t6
    LOAD_BE64 a3, a0, 16, t6
    LOAD_BE64 a4, a0, 8, t6
    LOAD_BE64 a5, a0, 0, t6
    lla     t4, 940f                        # below r?
    li      t0, 0
    ld      t1, 0(t4)
    BORROWOF a2, t1, t0, t2, t3
    ld      t1, 8(t4)
    BORROWOF a3, t1, t0, t2, t3
    ld      t1, 16(t4)
    BORROWOF a4, t1, t0, t2, t3
    ld      t1, 24(t4)
    BORROWOF a5, t1, t0, t2, t3
    beqz    t0, 9f
    sd      a2, 0(sp)
    sd      a3, 8(sp)
    sd      a4, 16(sp)
    sd      a5, 24(sp)
    mv      a0, sp                          # result = n * 2^512 / 2^256
    addi    a1, t4, KZG_FR_RECORD_R2
    mv      a2, s1
    call    crypto_kzg_fr_mul
    li      a0, CRYPTO_OK
    LEAVE   32
9:  li      a0, CRYPTO_INVALID_ENCODING
    LEAVE   32
END_FUNCTION crypto_kzg_fr_from_bytes

/*
 * crypto_kzg_fr_from_digest(digest, result) -> status: the 32 big-endian bytes, a
 * number n below 2^256, as n mod r (Fr.ofNat in hashToBlsField).
 */
LOCAL_FUNCTION crypto_kzg_fr_from_digest
    ENTER   32
    LOAD_BE64 a2, a0, 24, t6
    LOAD_BE64 a3, a0, 16, t6
    LOAD_BE64 a4, a0, 8, t6
    LOAD_BE64 a5, a0, 0, t6
    sd      a2, 0(sp)
    sd      a3, 8(sp)
    sd      a4, 16(sp)
    sd      a5, 24(sp)
    mv      a2, a1
    mv      a0, sp                          # n * 2^512 / 2^256, with n < 2^256
    lla     a1, 940f+KZG_FR_RECORD_R2
    call    crypto_kzg_fr_mul
    LEAVE   32
END_FUNCTION crypto_kzg_fr_from_digest

/* crypto_kzg_fr_from_u64(value, result) -> status: encode a little-endian u64 as Fr. */
LOCAL_FUNCTION crypto_kzg_fr_from_u64
    ENTER   32
    ld      t0, 0(a0)
    sd      t0, 0(sp)
    sd      zero, 8(sp)
    sd      zero, 16(sp)
    sd      zero, 24(sp)
    mv      a2, a1
    mv      a0, sp
    lla     a1, 940f+KZG_FR_RECORD_R2
    call    crypto_kzg_fr_mul
    li      a0, CRYPTO_OK
    LEAVE   32
END_FUNCTION crypto_kzg_fr_from_u64

/* crypto_kzg_fr_canonical(a, result): write the four little-endian Fr.val limbs. */
LOCAL_FUNCTION crypto_kzg_fr_canonical
    ENTER   32
    li      t0, 1
    sd      t0, 0(sp)
    sd      zero, 8(sp)
    sd      zero, 16(sp)
    sd      zero, 24(sp)
    mv      a2, a1
    mv      a1, sp                          # a * 1 / 2^256
    call    crypto_kzg_fr_mul
    LEAVE   32
END_FUNCTION crypto_kzg_fr_canonical

/* Preserve the downstream constant-pool displacements. */
    .rept 13
    c.nop
    .endr

/* crypto_kzg_fr_to_bytes(a, bytes): the 32 big-endian bytes of a (blsFieldToBytes). */
LOCAL_FUNCTION crypto_kzg_fr_to_bytes
    ENTER   32
    mv      s1, a1
    mv      a1, sp
    call    crypto_kzg_fr_canonical
    .irp i, 0, 1, 2, 3
    ld      t0, 8*\i(sp)
    STORE_BE64 t0, s1, 24-8*\i, t1
    .endr
    LEAVE   32
END_FUNCTION crypto_kzg_fr_to_bytes

/* ---------------------------------------------------------------- Roots of unity, bit reversal, FFT (Kzg) */

/* t0 = log2 of the power of two in rs. Uses t1. */
.macro LOG2 rs
    li      t0, 0
    mv      t1, \rs
82: srli    t1, t1, 1
    beqz    t1, 83f
    addi    t0, t0, 1
    j       82b
83:
.endm

/* rd = the low n bits of rs reversed (reverseBits), n in rn. Uses t1, t2, rs and rn change. */
.macro REV_BITS rd, rs, rn
    li      \rd, 0
84: beqz    \rn, 85f
    slli    \rd, \rd, 1
    andi    t1, \rs, 1
    or      \rd, \rd, t1
    srli    \rs, \rs, 1
    addi    \rn, \rn, -1
    j       84b
85:
.endm

/*
 * crypto_kzg_roots_of_unity(order, roots): write the natural-order Montgomery
 * powers of 7^((r - 1) / order), with an aligned LE64 input order.
 * The caller establishes that order is a power of two from 2 through 2^32.
 */
.set RU_E, 0
.set RU_W, 32
.set RU_U64, 64
.set RU_SIZE, 80
LOCAL_FUNCTION crypto_kzg_roots_of_unity
    ENTER   RU_SIZE
    mv      s1, a1
    ld      s2, 0(a0)
    LOG2    s2                              # k = log2 order; e = (r - 1) >> k
    li      t1, 64
    sub     t1, t1, t0                      # 64 - k
    lla     t2, 942f
    ld      a2, 0(t2)
    ld      a3, 8(t2)
    ld      a4, 16(t2)
    ld      a5, 24(t2)
    srl     a2, a2, t0
    sll     a6, a3, t1
    or      a2, a2, a6
    srl     a3, a3, t0
    sll     a6, a4, t1
    or      a3, a3, a6
    srl     a4, a4, t0
    sll     a6, a5, t1
    or      a4, a4, a6
    srl     a5, a5, t0
    sd      a2, RU_E(sp)
    sd      a3, RU_E+8(sp)
    sd      a4, RU_E+16(sp)
    sd      a5, RU_E+24(sp)
    li      t0, 7                           # w = 7^e
    sd      t0, RU_U64(sp)
    C2      crypto_kzg_fr_from_u64, sp, RU_U64, s1, 0
    C3      crypto_kzg_fr_pow, s1, 0, sp, RU_E, sp, RU_W
    SET_FR_ONE s1, 0                        # computePowers
    li      s3, 1
1:  bgeu    s3, s2, 9f
    slli    a2, s3, 5
    add     a2, s1, a2
    addi    a0, a2, -32
    addi    a1, sp, RU_W
    call    crypto_kzg_fr_mul
    addi    s3, s3, 1
    j       1b
9:  li      a0, 0
    LEAVE   RU_SIZE
END_FUNCTION crypto_kzg_roots_of_unity

    /* Keep the original space before the following function. */
    .p2align 4
987:
    .quad 0
988:
    .quad 1
    .space 20

/*
 * crypto_kzg_fft(vals, n, roots, inverse) -> status: the FFT of the n values at vals,
 * in place (fftField): the bit-reversal permutation, then the stages of
 * fftStages, each pair r < h of a block of 2 h values with the root at m r,
 * for m = n / (2 h). With inverse 1, root i is root (n - i) mod n and each
 * value is divided by n. n and inverse point to little-endian u64s;
 * roots holds the n-th roots of unity.
 */
.set KF_T, 0
.set KF_SUM, 32
.set KF_SIZE, 64
LOCAL_FUNCTION crypto_kzg_fft
    ENTER   KF_SIZE
    mv      s1, a0                          # vals
    ld      s2, 0(a1)                          # n
    mv      s3, a2                          # roots
    ld      s4, 0(a3)                          # inverse
    lla     a2, 985f
    call      crypto_kzg_bit_reversal
    li      s5, 0                           # log2 h
    srli    s6, s2, 1                       # m
1:  beqz    s6, 5f
    li      s7, 0                           # pair j < n / 2
2:  srl     t0, s7, s5                      # block b = j / h, r = j mod h
    li      t1, 1
    sll     t1, t1, s5                      # h
    addi    t2, t1, -1
    and     t2, s7, t2                      # r
    addi    t3, s5, 1
    sll     t0, t0, t3
    add     s8, t0, t2                      # i1 = 2 h b + r
    add     s9, s8, t1                      # i2 = i1 + h
    mul     t4, s6, t2                      # root index m r, or (n - m r) mod n
    beqz    s4, 3f
    sub     t4, s2, t4
    addi    t5, s2, -1
    and     t4, t4, t5
3:  addi    a2, sp, KF_T                    # t = x[i2] * root
    slli    a0, s9, 5
    add     a0, s1, a0
    slli    a1, t4, 5
    add     a1, s3, a1
    call    crypto_kzg_fr_mul
    slli    a2, s9, 5                       # x[i2] = x[i1] - t
    add     a2, s1, a2
    slli    a0, s8, 5
    add     a0, s1, a0
    addi    a1, sp, KF_T
    call    crypto_kzg_fr_sub
    slli    a0, s8, 5                       # x[i1] = x[i1] + t
    add     a0, s1, a0
    addi    a1, sp, KF_T
    addi    a2, sp, KF_SUM
    call    crypto_kzg_fr_add
    slli    t0, s8, 5
    add     t0, s1, t0
    COPY    t0, 0, sp, KF_SUM, 32
    addi    s7, s7, 1
    srli    t0, s2, 1
    bltu    s7, t0, 2b
    addi    s5, s5, 1
    srli    s6, s6, 1
    j       1b
5:  beqz    s4, 9f                          # inverse: times 1 / n
    /* With n = 2^k, double 2^(255-k) to encode 1/n in Montgomery form. */
    li      t0, 63
    sub     t0, t0, s5
    li      t1, 1
    sll     t1, t1, t0
    sd      zero, 0(sp)
    sd      zero, 8(sp)
    sd      zero, 16(sp)
    sd      t1, 24(sp)
    mv      a0, sp
    mv      a1, sp
    addi    a2, sp, KF_SUM
    call    crypto_kzg_fr_add
    li      s7, 0
6:  slli    a0, s7, 5
    add     a0, s1, a0
    addi    a1, sp, KF_SUM
    addi    a2, sp, KF_T
    call    crypto_kzg_fr_mul
    slli    t0, s7, 5
    add     t0, s1, t0
    COPY    t0, 0, sp, KF_T, 32
    addi    s7, s7, 1
    bltu    s7, s2, 6b
9:  li      a0, 0
    LEAVE   KF_SIZE
END_FUNCTION crypto_kzg_fft

/* crypto_kzg_shift_vals(vals, count, factor): vals[i] *= factor^i. Count points to an aligned LE64. */
.set SH_S, 0
.set SH_TMP, 32
.set SH_SIZE, 64
LOCAL_FUNCTION crypto_kzg_shift_vals
    ENTER   SH_SIZE
    mv      s1, a0
    ld      s2, 0(a1)
    mv      s3, a2
    lla     t4, 940f + KZG_FR_RECORD_ONE
    ADDR    t5, sp, SH_S
    li      t2, 4
2:  ld      t3, 0(t4)
    sd      t3, 0(t5)
    addi    t4, t4, 8
    addi    t5, t5, 8
    addi    t2, t2, -1
    bnez    t2, 2b
    li      s4, 0
1:  bgeu    s4, s2, 9f
    slli    a0, s4, 5
    add     a0, s1, a0
    addi    a1, sp, SH_S
    addi    a2, sp, SH_TMP
    call    crypto_kzg_fr_mul
    slli    t0, s4, 5
    add     t0, s1, t0
    COPY    t0, 0, sp, SH_TMP, 32
    RMUL    sp, SH_TMP, sp, SH_S, s3, 0
    COPY    sp, SH_S, sp, SH_TMP, 32
    addi    s4, s4, 1
    j       1b
9:  li      a0, 0
    LEAVE   SH_SIZE
END_FUNCTION crypto_kzg_shift_vals

/*
 * crypto_kzg_coset_fft(vals, n, roots, inverse) -> status.
 * Both scalar arguments point to aligned LE64 words. The shift factors
 * below are 7 and 1/7 in the same Montgomery representation as vals.
 */
LOCAL_FUNCTION crypto_kzg_coset_fft
    ENTER   0
    mv      s1, a0
    mv      s2, a1
    mv      s3, a2
    mv      s4, a3
    ld      t0, 0(a3)
    bnez    t0, 1f
    lla     a2, 991f
    call    crypto_kzg_shift_vals
    mv      a0, s1
    mv      a1, s2
    mv      a2, s3
    mv      a3, s4
    call    crypto_kzg_fft
    j       2f
1:  call    crypto_kzg_fft
    mv      a0, s1
    mv      a1, s2
    lla     a2, 992f
    call    crypto_kzg_shift_vals
2:  LEAVE   0
END_FUNCTION crypto_kzg_coset_fft

    .2byte  0x0001
    .p2align 3
991:
    .quad   0x0000000efffffff1, 0x17e363d300189c0f, 0xff9c57876f8457b0, 0x351332208fc5a8c4
992:
    .quad   0xdb6db6dadb6db6dc, 0xe6b5824adb6cc6da, 0xf8b356e005810db9, 0x66d0f1e660ec4796

/*
 * crypto_kzg_blob_to_poly(bytes, count, poly) -> status: count field
 * elements of 32 big-endian bytes (bytesToBlsFields). CRYPTO_INVALID_ENCODING
 * when one is r or more. Count is a pointer to an aligned LE64 word.
 */
LOCAL_FUNCTION crypto_kzg_blob_to_poly
    ENTER   0
    mv      s3, a2
    mv      s2, a0
    ld      s1, 0(a1)
    li      s4, 0
1:  bgeu    s4, s1, 8f
    slli    a1, s4, 5
    add     a0, s2, a1
    add     a1, s3, a1
    call    crypto_kzg_fr_from_bytes
    bnez    a0, 9f
    addi    s4, s4, 1
    j       1b
8:  li      a0, CRYPTO_OK
9:  LEAVE   0
END_FUNCTION crypto_kzg_blob_to_poly

/*
 * crypto_kzg_eval_to_coeff(poly, roots) -> status: the 4096 coefficients of the
 * polynomial of 4096 values, in place (polynomialEvalToCoeff): the inverse
 * FFT of the bit-reversed values. roots receives the 4096-th roots of unity.
 */
LOCAL_FUNCTION crypto_kzg_eval_to_coeff
    ENTER   0
    mv      s1, a0
    mv      s2, a1
    mv      a0, s2
    mv      a1, a0
    lla     a0, .Lkzg_order_4096
    call    crypto_kzg_roots_of_unity
    mv      a0, s1
    lla     a1, 983f
    lla     a2, 985f
    call    crypto_kzg_bit_reversal
    mv      a0, s1
    lla     a1, 983f
    mv      a2, s2
    lla     a3, 988b
    call    crypto_kzg_fft
    LEAVE   0
END_FUNCTION crypto_kzg_eval_to_coeff

/* Copy the n bytes (a multiple of 8) at rs to rd; rd and rs end past them. Uses t0, rn ends at 0. */
.macro COPY_BYTES rd, rs, rn
86: ld      t0, 0(\rs)
    sd      t0, 0(\rd)
    addi    \rs, \rs, 8
    addi    \rd, \rd, 8
    addi    \rn, \rn, -8
    bnez    \rn, 86b
.endm

/* Zero the n bytes (a multiple of 8, not 0) at rd; rd ends past them, rn at 0. */
.macro ZERO_BYTES rd, rn
87: sd      zero, 0(\rd)
    addi    \rd, \rd, 8
    addi    \rn, \rn, -8
    bnez    \rn, 87b
.endm

/*
 * crypto_kzg_extended_cells(coeff, values, roots, cells) -> status: the cells of the 4096
 * coefficients at coeff (cellsOfExtendedEvaluations of extendedEvaluations):
 * zero padding to 8192, the FFT over the 8192-th roots of unity, the
 * bit-reversal permutation, then 32 big-endian bytes per value. The other two
 * outputs are the evaluations and the forward root table.
 */
LOCAL_FUNCTION crypto_kzg_extended_cells
    ENTER   0
    mv      s1, a1
    mv      s2, a2
    mv      s3, a3
    li      a4, 131072
    add     a4, a4, a1
    li      a5, 16384
1:  ld      a3, 0(a0)
    sd      a3, 0(a1)
    sd      zero, 0(a4)
    addi    a0, a0, 8
    addi    a1, a1, 8
    addi    a4, a4, 8
    addi    a5, a5, -1
    bnez    a5, 1b
    mv      a0, s2
    mv      a1, a0
    lla     a0, .Lkzg_order_8192
    call    crypto_kzg_roots_of_unity
    mv      a0, s1
    lla     a1, 984f
    mv      a2, s2
    lla     a3, 987b
    call    crypto_kzg_fft
    mv      a0, s1
    lla     a1, 984f
    lla     a2, 985f
    call    crypto_kzg_bit_reversal
    li      s4, 8192
3:  mv      a0, s1
    mv      a1, s3
    call    crypto_kzg_fr_to_bytes
    addi    s1, s1, 32
    addi    s3, s3, 32
    addi    s4, s4, -1
    bnez    s4, 3b
    LEAVE   0
END_FUNCTION crypto_kzg_extended_cells

/* Keep subsequent KZG literals at their checked PC-relative offsets. */
    .org    crypto_kzg_extended_cells + 0xd0

/* Branch to label when the scratch at rs holds fewer than CRYPTO_KZG_SCRATCH + rn * CRYPTO_KZG_SCRATCH_PER_ENTRY bytes. Uses t0, t1. */
.macro KZG_SCRATCH_CHECK rs, rn, label
    slli    t0, \rn, 13
    li      t1, CRYPTO_KZG_SCRATCH
    add     t0, t0, t1
    ld      t1, 0(\rs)
    bltu    t1, t0, \label
.endm

/* crypto_kzg_compute_cells(blob, scratch, cells) -> status: computeCells. work: the polynomial, then 524288 bytes. */
FUNCTION crypto_kzg_compute_cells
    ENTER   0
    mv      s1, a0
    mv      s2, a1
    mv      s3, a2
    li      t0, CRYPTO_KZG_SCRATCH
    ld      t1, 0(s2)
    bltu    t1, t0, 8f
    addi    s4, s2, 8                       # the polynomial
    mv      a2, s4
    mv      a0, s1
    lla     a1, .Lkzg_order_4096
    call    crypto_kzg_blob_to_poly
    bnez    a0, 9f
    li      t0, 131072
    add     s5, s4, t0
    mv      a0, s4
    mv      a1, s5
    call    crypto_kzg_eval_to_coeff
    mv      a0, s4
    mv      a1, s5
    li      a2, 262144
    add     a2, a2, a1
    mv      a3, s3
    call    crypto_kzg_extended_cells
    li      a0, CRYPTO_OK
9:  LEAVE   0
8:  li      a0, CRYPTO_BUFFER_TOO_SMALL
    LEAVE   0
END_FUNCTION crypto_kzg_compute_cells

/* ---------------------------------------------------------------- Trusted setup (TrustedSetup.lean) */

/* crypto_kzg_trusted_setup_of_bytes(g1_lagrange, g1_monomial, g2_monomial, settings) -> status: TrustedSetup.ofBytes. */
FUNCTION crypto_kzg_trusted_setup_of_bytes
    ENTER   0
    mv      s1, a0
    mv      s2, a1
    mv      s3, a2
    mv      s4, a3
    ld      t0, CRYPTO_BYTES_COUNT(s1)      # the counts
    li      t1, CRYPTO_KZG_SETUP_G1_SIZE
    bne     t0, t1, 8f
    ld      t0, CRYPTO_BYTES_COUNT(s2)
    bne     t0, t1, 8f
    ld      t0, CRYPTO_BYTES_COUNT(s3)
    li      t1, CRYPTO_KZG_SETUP_G2_SIZE
    bne     t0, t1, 8f
    ld      s5, CRYPTO_BYTES_OFFSET(s1)     # Lagrange point i at rev(i)
    add     s5, s1, s5
    li      s6, 0
1:  mv      a2, s6
    li      a3, 12
    REV_BITS a4, a2, a3
    li      t0, BLS_G1
    mul     a1, a4, t0
    add     a1, s4, a1
    li      t0, 48
    mul     a0, s6, t0
    add     a0, s5, a0
    call    crypto_bls_g1_uncompress
    bnez    a0, 8f
    addi    s6, s6, 1
    li      t0, 4096
    bltu    s6, t0, 1b
    ld      s5, CRYPTO_BYTES_OFFSET(s2)     # the monomial points
    add     s5, s2, s5
    li      t0, CRYPTO_KZG_SETTINGS_G1_MONOMIAL
    add     s7, s4, t0
    li      s6, 0
2:  li      t0, BLS_G1
    mul     a1, s6, t0
    add     a1, s7, a1
    li      t0, 48
    mul     a0, s6, t0
    add     a0, s5, a0
    call    crypto_bls_g1_uncompress
    bnez    a0, 8f
    addi    s6, s6, 1
    li      t0, 4096
    bltu    s6, t0, 2b
    ld      s5, CRYPTO_BYTES_OFFSET(s3)     # the G2 points
    add     s5, s3, s5
    li      t0, CRYPTO_KZG_SETTINGS_G2_MONOMIAL
    add     s7, s4, t0
    li      s6, 0
3:  li      t0, BLS_G2
    mul     a1, s6, t0
    add     a1, s7, a1
    li      t0, 96
    mul     a0, s6, t0
    add     a0, s5, a0
    call    crypto_bls_g2_uncompress
    bnez    a0, 8f
    addi    s6, s6, 1
    li      t0, 65
    bltu    s6, t0, 3b
    li      a0, CRYPTO_OK
    LEAVE   0
8:  li      a0, CRYPTO_KZG_INVALID_TRUSTED_SETUP
    LEAVE   0
END_FUNCTION crypto_kzg_trusted_setup_of_bytes

/* ---------------------------------------------------------------- Challenges and point checks (Core.lean) */

/*
 * crypto_kzg_validate_g1(bytes, point) -> status: validateKzgG1Point: the
 * point at infinity for 0xC0 followed by 47 zero bytes, else
 * crypto_bls_key_validate_point. CRYPTO_INVALID_PUBLIC_KEY otherwise.
 */
LOCAL_FUNCTION crypto_kzg_validate_g1
    ENTER   0
    mv      s1, a0
    mv      s2, a1
    lbu     t0, 0(s1)
    li      t1, 0xC0
    bne     t0, t1, 1f
    TAIL_ZERO s1, 48
    bnez    t0, 1f
    G1_ZERO s2, 0
    li      a0, CRYPTO_OK
    LEAVE   0
1:  mv      a0, s1
    mv      a1, s2
    call    crypto_bls_key_validate_point
    LEAVE   0
END_FUNCTION crypto_kzg_validate_g1

/*
 * crypto_kzg_challenge(blob, commitment, scratch, result): computeChallenge.
 * SHA-256 of "FSBLOBVERIFY_V1_" || I2OSP(4096, 16) || blob || commitment, as
 * a number mod r. The size word precedes the transcript ByteList and digest.
 */
.set CH_DIGEST, 131200
LOCAL_FUNCTION crypto_kzg_challenge
    ENTER   0
    ld      t0, 0(a2)
    li      t1, CRYPTO_KZG_CHALLENGE_SCRATCH
    bltu    t0, t1, 2f
    mv      s1, a3
    mv      s2, a0
    mv      s3, a1
    addi    s4, a2, 8
    li      t0, CH_DIGEST                   # size, offset 24, count 131152
    sd      t0, 0(s4)
    li      t0, 24
    sd      t0, 8(s4)
    li      t0, 131152
    sd      t0, 16(s4)
    lla     t1, 945f
    ld      t0, 0(t1)
    sd      t0, 24(s4)
    ld      t0, 8(t1)
    sd      t0, 32(s4)
    sd      zero, 40(s4)                    # I2OSP(4096, 16): byte 14 is 0x10
    li      t0, 0x10
    slli    t0, t0, 48
    sd      t0, 48(s4)
    addi    a3, s4, 56                      # the blob, then the commitment
    mv      a4, s2
    li      a5, 131072
    COPY_BYTES a3, a4, a5
    mv      a4, s3
    li      a5, 48
    COPY_BYTES a3, a4, a5
    mv      a0, s4
    li      t0, CH_DIGEST
    add     a1, s4, t0
    CALL_GLOBAL crypto_sha256
    mv      a1, s1
    li      t0, CH_DIGEST
    add     a0, s4, t0
    call    crypto_kzg_fr_from_digest
    j       3f
2:  li      a0, CRYPTO_BUFFER_TOO_SMALL
3:  LEAVE   0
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
    ENTER   0
    mv      s1, a0
    mv      s2, a1
    mv      s3, a2
    mv      s4, a3
    li      t0, CRYPTO_KZG_SCRATCH
    ld      t1, 0(s3)
    bltu    t1, t0, 7f
    addi    s5, s3, 8                       # work
    mv      a2, s5
    mv      a0, s1
    lla     a1, .Lkzg_order_4096
    call    crypto_kzg_blob_to_poly
    bnez    a0, 9f
    mv      a0, s2
    li      t0, CC_POINT
    add     a1, s5, t0
    call    crypto_kzg_validate_g1
    bnez    a0, 8f
    li      t0, CC_FR
    add     a3, s5, t0
    mv      a0, s1
    mv      a1, s2
    li      t0, CC_WORK
    add     a2, s5, t0
    li      t0, CRYPTO_KZG_CHALLENGE_SCRATCH
    sd      t0, 0(a2)
    call    crypto_kzg_challenge
    C2      crypto_kzg_fr_to_bytes, s5, CC_FR, s4, 0
    li      a0, CRYPTO_OK
9:  LEAVE   0
7:  li      a0, CRYPTO_BUFFER_TOO_SMALL
    LEAVE   0
8:  li      a0, CRYPTO_KZG_INVALID_COMMITMENT
    LEAVE   0
END_FUNCTION crypto_kzg_compute_challenge

/* ---------------------------------------------------------------- Linear combinations and evaluation (Core.lean, Polynomials.lean) */

/* The generator of G1 as a G1 point at rd + od. Uses t2 to t6. */
.macro G1_GEN rd, od
    lla     t0, 904f
    COPY    \rd, \od, t0, 0, 96
    SET_ONE \rd, \od + 96
.endm

/* The generator of G2 as a G2 point at rd + od. Uses t0, t2 to t6. */
.macro G2_GEN rd, od
    lla     t0, 905f
    COPY    \rd, \od, t0, 0, 192
    SET_ONE \rd, \od + 192
    ZERO    \rd, \od + 240, 48
.endm

/*
 * crypto_kzg_g1_lincomb(points, scalars, n, work, result) -> status.
 * Eight-bit Pippenger windows in EthLib order. Work starts with its size,
 * followed by 32*n scalar bytes and 258 points. Bucket zero receives
 * each sum before it is copied back to the first operand.
 */
.macro LC_COPY src, dst
    li      t0, 0
81: add     t1, \src, t0
    ld      t2, 0(t1)
    add     t1, \dst, t0
    sd      t2, 0(t1)
    addi    t0, t0, 8
    li      t1, 144
    bltu    t0, t1, 81b
.endm

.macro LC_ADD
    mv      s8, a0
    mv      a2, s5
    CALL_GLOBAL crypto_bls_g1_add
    LC_COPY s5, s8
.endm

LOCAL_FUNCTION crypto_kzg_g1_lincomb
    ENTER   0
    mv      s1, a4                          # result
    mv      s2, a0                          # points
    ld      s3, 0(a2)                       # n
    addi    s4, a3, 8                       # canonical scalars
    slli    t0, s3, 5
    add     s5, s4, t0                      # temporary then buckets 1..255
    li      t1, 37160
    add     t1, t1, t0
    ld      t2, 0(a3)
    li      a0, 1
    bltu    t2, t1, 99f
    mv      s9, a1
    lla     t3, 998f
    LC_COPY t3, s1
    beqz    s3, 98f
    li      s6, 0
1:  slli    t0, s6, 5
    add     a0, s9, t0
    add     a1, s4, t0
    call    crypto_kzg_fr_canonical
    addi    s6, s6, 1
    bltu    s6, s3, 1b
    li      s9, 36864
    add     s9, s9, s5                      # running, partial
    li      s7, 32
2:  addi    s7, s7, -1                      # find the top nonzero byte
    li      s6, 0
3:  slli    t0, s6, 5
    add     t0, t0, s4
    add     t0, t0, s7
    lbu     t1, 0(t0)
    bnez    t1, 4f
    addi    s6, s6, 1
    bltu    s6, s3, 3b
    bnez    s7, 2b
    j       98f
4:  li      s6, 1                           # initialise buckets and both sums
    lla     t3, 998f
5:  li      t4, 144
    mul     t4, s6, t4
    add     t4, t4, s5
    LC_COPY t3, t4
    addi    s6, s6, 1
    li      t0, 258
    bltu    s6, t0, 5b
    li      s6, 0
6:  slli    t0, s6, 5                       # msmBuckets
    add     t0, t0, s4
    add     t0, t0, s7
    lbu     t1, 0(t0)
    beqz    t1, 7f
    li      t0, 144
    mul     a0, t1, t0
    add     a0, s5, a0
    mul     a1, s6, t0
    add     a1, s2, a1
    LC_ADD
7:  addi    s6, s6, 1
    bltu    s6, s3, 6b
    li      s6, 255
8:  li      t0, 144                         # msmRunning
    mv      a0, s9
    mul     a1, s6, t0
    add     a1, s5, a1
    LC_ADD
    addi    a0, s9, 144
    mv      a1, s9
    LC_ADD
    addi    s6, s6, -1
    bnez    s6, 8b
    mv      a0, s1                          # msmCombine
    addi    a1, s9, 144
    LC_ADD
    beqz    s7, 98f
    addi    s7, s7, -1
    li      s6, 8
9:  mv      a0, s1
    mv      a1, s1
    LC_ADD
    addi    s6, s6, -1
    bnez    s6, 9b
    j       4b
98: li      a0, 0
99: LEAVE   0
END_FUNCTION crypto_kzg_g1_lincomb

/* Use the first word of the caller's workspace for n. */
.macro KZG_LINCOMB
    sd      a3, 0(a4)
    li      t0, 37160
    slli    a3, a3, 5
    add     t0, t0, a3
    sd      t0, 8(a4)
    mv      t0, a0
    mv      a0, a1
    mv      a1, a2
    mv      a2, a4
    addi    a3, a4, 8
    mv      a4, t0
    call    crypto_kzg_g1_lincomb
.endm

/* crypto_kzg_blob_to_kzg_commitment(settings, blob, scratch, commitment) -> status: blobToKzgCommitment. */
.set BC_POINT, 131072
.set BC_WORK, 131216
FUNCTION crypto_kzg_blob_to_kzg_commitment
    ENTER   0
    mv      s1, a0
    mv      s2, a1
    mv      s3, a2
    mv      s4, a3
    li      t0, CRYPTO_KZG_SCRATCH
    ld      t1, 0(s3)
    bltu    t1, t0, 8f
    addi    s5, s3, 8
    mv      a2, s5
    mv      a0, s2
    lla     a1, .Lkzg_order_4096
    call    crypto_kzg_blob_to_poly
    bnez    a0, 9f
    li      t0, BC_POINT
    add     s6, s5, t0
    mv      a0, s6
    addi    a1, s1, CRYPTO_KZG_SETTINGS_G1_LAGRANGE
    mv      a2, s5
    li      a3, 4096
    addi    a4, s6, (BC_WORK - BC_POINT)
    KZG_LINCOMB
    G2      crypto_bls_g1_compress, s6, 0, s4, 0
    li      a0, CRYPTO_OK
9:  LEAVE   0
8:  li      a0, CRYPTO_BUFFER_TOO_SMALL
    LEAVE   0
END_FUNCTION crypto_kzg_blob_to_kzg_commitment

/* crypto_kzg_compute_cells_and_kzg_proofs(settings, blob, scratch, cells, proofs) -> status: computeCellsAndKzgProofs. */
FUNCTION crypto_kzg_compute_cells_and_kzg_proofs
    ENTER   0
    mv      s1, a0
    mv      s2, a1
    mv      s3, a2
    mv      s4, a3
    mv      s5, a4
    li      t0, CRYPTO_KZG_SCRATCH
    ld      t1, 0(s3)
    bltu    t1, t0, 8f
    addi    s6, s3, 8                       # the polynomial, then the roots, then the work of crypto_kzg_fk20
    mv      a2, s6
    mv      a0, s2
    lla     a1, .Lkzg_order_4096
    call    crypto_kzg_blob_to_poly
    bnez    a0, 9f
    mv      a0, s6
    li      t0, 131072
    add     a1, s6, t0
    call    crypto_kzg_eval_to_coeff
    mv      a0, s1
    mv      a1, s6
    li      t0, 262144
    add     a2, s6, t0
    mv      a3, s4
    mv      a4, s5
    call    crypto_kzg_fk20
    li      a0, CRYPTO_OK
9:  LEAVE   0
8:  li      a0, CRYPTO_BUFFER_TOO_SMALL
    LEAVE   0
END_FUNCTION crypto_kzg_compute_cells_and_kzg_proofs

/* Preserve the checked displacements of the domain and quotient code. */
    .space 80

/* crypto_kzg_domain(domain): the bit-reversed 4096-th roots of unity (rootsOfUnityBrp 4096). */
LOCAL_FUNCTION crypto_kzg_domain
    ENTER   0
    mv      s1, a0
    mv      a1, a0
    lla     a0, .Lkzg_order_4096
    call    crypto_kzg_roots_of_unity
    mv      a0, s1
    lla     a1, 983f
    lla     a2, 985f
    call    crypto_kzg_bit_reversal
    LEAVE   0
END_FUNCTION crypto_kzg_domain

/*
 * crypto_kzg_evaluate(z, poly, work, result): p(z) for the 4096 values at
 * poly (evaluatePolynomialInEvaluationForm): value i when z is point i of
 * the domain, else (z^4096 - 1) / 4096 times the sum of p_i d_i / (z - d_i).
 * work holds 393216 bytes: the domain, z - d_i, then the inverses. z is not
 * in work. Return CRYPTO_OK.
 */
.set EV_T, 0
.set EV_E, 64
.set EV_SIZE, 96
LOCAL_FUNCTION crypto_kzg_evaluate
    ENTER   EV_SIZE
    mv      s1, a3
    mv      s2, a1
    mv      s3, a0
    mv      s4, a2                          # the domain
    li      t0, 131072
    add     s5, s4, t0                      # z - d_i
    li      t0, 262144
    add     s6, s4, t0                      # the inverses
    mv      a0, s4
    call    crypto_kzg_domain
    li      s7, 0                           # z in the domain: its value
1:  slli    a1, s7, 5
    add     a1, s4, a1
    mv      a2, s3
    ld      a0, 0(a1)
    ld      a3, 0(a2)
    xor     a0, a0, a3
    .irp i, 8, 16, 24
    ld      a4, \i(a1)
    ld      a3, \i(a2)
    xor     a4, a4, a3
    or      a0, a0, a4
    .endr
    bnez    a0, 2f
    slli    a1, s7, 5
    add     a1, s2, a1
    .irp i, 0, 8, 16, 24
    ld      a2, \i(a1)
    sd      a2, \i(s1)
    .endr
    j       5f
2:  addi    s7, s7, 1
    li      t0, 4096
    bltu    s7, t0, 1b
    li      s7, 0
3:  slli    a1, s7, 5
    add     a2, s5, a1
    mv      a0, s3
    add     a1, s4, a1
    call    crypto_kzg_fr_sub
    addi    s7, s7, 1
    li      t0, 4096
    bltu    s7, t0, 3b
    mv      a2, s6
    mv      a0, s5
    lla     a1, .Lkzg_order_4096
    call    crypto_kzg_batch_inverse
    .irp i, 0, 8, 16, 24
    sd      zero, \i(s1)
    .endr
    li      s7, 0
4:  slli    a1, s7, 5                       # acc += p_i d_i inv_i
    addi    a2, sp, EV_T
    add     a0, s2, a1
    add     a1, s4, a1
    call    crypto_kzg_fr_mul
    addi    a0, sp, EV_T
    slli    a1, s7, 5
    add     a1, s6, a1
    addi    a2, sp, EV_E
    call    crypto_kzg_fr_mul
    C3      crypto_kzg_fr_add, s1, 0, sp, EV_E, sp, EV_T
    .irp i, 0, 8, 16, 24
    ld      t3, EV_T+\i(sp)
    sd      t3, \i(s1)
    .endr
    addi    s7, s7, 1
    li      t0, 4096
    bltu    s7, t0, 4b
    li      t0, 4096                        # r = z^4096 - 1
    sd      t0, EV_E(sp)
    sd      zero, EV_E+8(sp)
    sd      zero, EV_E+16(sp)
    sd      zero, EV_E+24(sp)
    C3      crypto_kzg_fr_pow, s3, 0, sp, EV_E, sp, EV_T
    addi    a0, sp, EV_T
    mv      a1, s4
    addi    a2, sp, EV_E
    call    crypto_kzg_fr_sub
    RMUL    sp, EV_T, s1, 0, sp, EV_E          # acc r / 4096
    # Montgomery encoding of 1 / 4096 = 2^244.
    li      t0, 1
    slli    t0, t0, 52
    sd      zero, EV_E(sp)
    sd      zero, EV_E+8(sp)
    sd      zero, EV_E+16(sp)
    sd      t0, EV_E+24(sp)
    RMUL    s1, 0, sp, EV_T, sp, EV_E
5:  li      a0, 0
    LEAVE   EV_SIZE
END_FUNCTION crypto_kzg_evaluate

/* Retain the checked linked placement of subsequent routines and the shared pool. */
    .rept   21
    c.nop
    .endr

/*
 * crypto_kzg_quotient_in_domain(z, poly, y, work, result): the quotient at the
 * domain point z (computeQuotientEvalWithinDomain): the sum over the points
 * d_i != z of (p_i - y) d_i / (z (z - d_i)). work holds 393216 bytes. z and
 * y are not in work. Batch inversion maps a zero denominator to zero,
 * so the matching point contributes zero. Return CRYPTO_OK.
 */
.set QD_T, 0
.set QD_SUM, 32
.set QD_SIZE, 64
LOCAL_FUNCTION crypto_kzg_quotient_in_domain
    ENTER   QD_SIZE
    mv      s1, a4
    mv      s2, a0                          # z
    mv      s3, a1                          # poly
    mv      s4, a2                          # y
    mv      s5, a3                          # the domain
    li      t0, 131072
    add     s6, s5, t0                      # z (z - d_i)
    li      t0, 262144
    add     s7, s5, t0                      # the inverses
    mv      a0, s5
    call    crypto_kzg_domain
    li      s8, 0
1:  slli    a1, s8, 5
    addi    a2, sp, QD_T
    mv      a0, s2
    add     a1, s5, a1
    call    crypto_kzg_fr_sub
    slli    a2, s8, 5
    add     a2, s6, a2
    mv      a0, s2
    addi    a1, sp, QD_T
    call    crypto_kzg_fr_mul
    addi    s8, s8, 1
    li      t0, 4096
    bltu    s8, t0, 1b
    mv      a2, s7
    mv      a0, s6
    lla     a1, .Lkzg_order_4096
    call    crypto_kzg_batch_inverse
    .irp i, 0, 8, 16, 24
    sd      zero, \i(s1)
    .endr
    li      s8, 0
2:  slli    s9, s8, 5
    add     s9, s5, s9
    addi    a2, sp, QD_T
    slli    a0, s8, 5
    add     a0, s3, a0
    mv      a1, s4
    call    crypto_kzg_fr_sub
    RMUL    sp, QD_SUM, sp, QD_T, s9, 0
    addi    a0, sp, QD_SUM
    slli    a1, s8, 5
    add     a1, s7, a1
    addi    a2, sp, QD_T
    call    crypto_kzg_fr_mul
    C3      crypto_kzg_fr_add, s1, 0, sp, QD_T, sp, QD_SUM
    .irp i, 0, 8, 16, 24
    ld      t3, QD_SUM+\i(sp)
    sd      t3, \i(s1)
    .endr
    addi    s8, s8, 1
    li      t0, 4096
    bltu    s8, t0, 2b
    li      a0, 0
    LEAVE   QD_SIZE
END_FUNCTION crypto_kzg_quotient_in_domain
/* Preserve the linked offsets to the shared KZG literal pool. */
    .space 22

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
LOCAL_FUNCTION crypto_kzg_proof_impl
    ENTER   0
    mv      s1, a0                          # settings
    mv      s2, a1                          # poly
    mv      s3, a2                          # z
    mv      s4, a3                          # work
    mv      s5, a4                          # proof
    mv      s6, a5                          # y
    mv      a3, s6
    mv      a1, s2
    mv      a0, s3
    li      t0, PI_WORK
    add     a2, s4, t0
    li      a4, 393216                      /* scratch size */
    sd      a4, 0(a2)
    call    crypto_kzg_evaluate
    mv      a0, s4
    call    crypto_kzg_domain
    li      s7, 0
1:  slli    s8, s7, 5                       # p_i - y, and d_i - z
    li      t0, PI_SHIFT
    add     a2, s4, t0
    add     a2, a2, s8
    add     a0, s2, s8
    mv      a1, s6
    call    crypto_kzg_fr_sub
    li      t0, PI_DEN
    add     a2, s4, t0
    add     a2, a2, s8
    add     a0, s4, s8
    mv      a1, s3
    call    crypto_kzg_fr_sub
    addi    s7, s7, 1
    li      t0, 4096
    bltu    s7, t0, 1b
    li      t0, PI_INV
    add     a2, s4, t0
    li      t0, PI_DEN
    add     a0, s4, t0
    lla     a1, .Lkzg_order_4096
    call    crypto_kzg_batch_inverse
    li      s7, 0
2:  slli    s8, s7, 5
    li      t0, PI_DEN
    add     s9, s4, t0
    add     s9, s9, s8
    IS_ZERO s9, 0, 32
    bnez    t0, 3f
    li      t0, PI_Q                        # z is the domain point d_i
    add     a4, s4, t0
    add     a4, a4, s8
    add     a0, s4, s8
    mv      a1, s2
    mv      a2, s6
    li      t0, PI_WORK
    add     a3, s4, t0
    li      a5, 393216                      /* scratch size, preserving the result in a4 */
    sd      a5, 0(a3)
    call    crypto_kzg_quotient_in_domain
    j       4f
3:  li      t0, PI_Q
    add     a2, s4, t0
    add     a2, a2, s8
    li      t0, PI_SHIFT
    add     a0, s4, t0
    add     a0, a0, s8
    li      t0, PI_INV
    add     a1, s4, t0
    add     a1, a1, s8
    call    crypto_kzg_fr_mul
4:  addi    s7, s7, 1
    li      t0, 4096
    bltu    s7, t0, 2b
    mv      a0, s5
    addi    a1, s1, CRYPTO_KZG_SETTINGS_G1_LAGRANGE
    li      t0, PI_Q
    add     a2, s4, t0
    li      a3, 4096
    li      t0, PI_WORK
    add     a4, s4, t0
    KZG_LINCOMB
    LEAVE   0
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
    ENTER   0
    mv      s1, a0
    mv      s2, a1
    mv      s3, a2
    addi    s4, s2, VI_PAIRS                # pair 1: (C - [y], -[1])
    C2      crypto_kzg_fr_neg, s2, VI_Y, s2, VI_WORK
    C2      crypto_kzg_fr_canonical, s2, VI_WORK, s2, VI_K
    G1_GEN  s4, 8
    C3      crypto_bls_g1_mul, s4, 8, s2, VI_K, s2, VI_WORK
    G3      crypto_bls_g1_add, s2, VI_C, s2, VI_WORK, s4, 8
    G2_GEN  s4, 152
    /* G2_GEN leaves t0 pointing at the generator. Read Y from the table. */
    C2      crypto_bls_fp2_neg, t0, 96, s4, 152+96
    COPY    s4, 440, s2, VI_P, BLS_G1       # pair 2: (proof, [s] - [z])
    C2      crypto_kzg_fr_neg, s2, VI_Z, s2, VI_WORK
    C2      crypto_kzg_fr_canonical, s2, VI_WORK, s2, VI_K
    G2_GEN  s4, 584
    C3      crypto_bls_g2_mul, s4, 584, s2, VI_K, s2, VI_WORK
    C3      crypto_bls_g2_add, s1, 0, s2, VI_WORK, s4, 584
    li      t0, 2
    sd      t0, 0(s4)
    mv      a0, s4
    addi    a1, s2, VI_WORK
    mv      a2, s3
    call    crypto_bls_pairing_check
    LEAVE   0
END_FUNCTION crypto_kzg_verify_impl

/* ---------------------------------------------------------------- Blob functions (Core.lean) */

/* crypto_kzg_compute_kzg_proof(settings, blob, z, scratch, proof, y) -> status: computeKzgProof. */
.set KP_Z, 131072
.set KP_Y, 131104
.set KP_POINT, 131136
.set KP_WORK, 131280
FUNCTION crypto_kzg_compute_kzg_proof
    ENTER   0
    mv      s1, a0
    mv      s2, a1
    mv      s3, a2
    mv      s4, a3
    mv      s5, a4
    mv      s6, a5
    li      t0, CRYPTO_KZG_SCRATCH
    ld      t1, 0(s4)
    bltu    t1, t0, 8f
    addi    s7, s4, 8
    mv      a2, s7
    mv      a0, s2
    lla     a1, .Lkzg_order_4096
    call    crypto_kzg_blob_to_poly
    bnez    a0, 9f
    li      t0, KP_Z
    add     s8, s7, t0
    mv      a0, s3
    mv      a1, s8
    call    crypto_kzg_fr_from_bytes
    bnez    a0, 9f
    mv      a0, s1
    mv      a1, s7
    mv      a2, s8
    addi    a3, s8, (KP_WORK - KP_Z)
    addi    a4, s8, (KP_POINT - KP_Z)
    addi    a5, s8, (KP_Y - KP_Z)
    call    crypto_kzg_proof_impl
    G2      crypto_bls_g1_compress, s8, (KP_POINT - KP_Z), s5, 0
    C2      crypto_kzg_fr_to_bytes, s8, (KP_Y - KP_Z), s6, 0
    li      a0, CRYPTO_OK
9:  LEAVE   0
8:  li      a0, CRYPTO_BUFFER_TOO_SMALL
    LEAVE   0
END_FUNCTION crypto_kzg_compute_kzg_proof

/* crypto_kzg_verify_kzg_proof(settings, commitment, z, y, proof, scratch, valid) -> status: verifyKzgProof. */
FUNCTION crypto_kzg_verify_kzg_proof
    ENTER   0
    mv      s1, a0
    mv      s2, a1
    mv      s3, a2
    mv      s4, a3
    mv      s5, a4
    mv      s6, a5
    mv      s7, a6
    KZG_SCRATCH_CHECK s6, zero, 8f
    addi    s8, s6, 8                       # the area of crypto_kzg_verify_impl
    C2      crypto_kzg_validate_g1, s2, 0, s8, VI_C
    bnez    a0, 5f
    C2      crypto_kzg_fr_from_bytes, s3, 0, s8, VI_Z
    bnez    a0, 9f
    C2      crypto_kzg_fr_from_bytes, s4, 0, s8, VI_Y
    bnez    a0, 9f
    C2      crypto_kzg_validate_g1, s5, 0, s8, VI_P
    bnez    a0, 6f
    li      t0, CRYPTO_KZG_SETTINGS_G2_MONOMIAL + BLS_G2    # [s]
    add     a0, s1, t0
    mv      a1, s8
    mv      a2, s7
    call    crypto_kzg_verify_impl
    li      a0, CRYPTO_OK
9:  LEAVE   0
8:  li      a0, CRYPTO_BUFFER_TOO_SMALL
    LEAVE   0
5:  li      a0, CRYPTO_KZG_INVALID_COMMITMENT
    LEAVE   0
6:  li      a0, CRYPTO_KZG_INVALID_PROOF
    LEAVE   0
END_FUNCTION crypto_kzg_verify_kzg_proof

/* crypto_kzg_compute_blob_kzg_proof(settings, blob, commitment, scratch, proof) -> status: computeBlobKzgProof. */
FUNCTION crypto_kzg_compute_blob_kzg_proof
    ENTER   0
    mv      s1, a0
    mv      s2, a1
    mv      s3, a2
    mv      s4, a3
    mv      s5, a4
    li      t0, CRYPTO_KZG_SCRATCH
    ld      t1, 0(s4)
    bltu    t1, t0, 8f
    addi    s6, s4, 8
    li      t0, KP_Z
    add     s7, s6, t0
    mv      a0, s3                          # bytesToKzgCommitment
    addi    a1, s7, (KP_POINT - KP_Z)
    call    crypto_kzg_validate_g1
    bnez    a0, 7f
    mv      a2, s6
    mv      a0, s2
    lla     a1, .Lkzg_order_4096
    call    crypto_kzg_blob_to_poly
    bnez    a0, 9f
    mv      a3, s7                          # z = the challenge
    mv      a0, s2
    mv      a1, s3
    addi    a2, s7, (KP_WORK - KP_Z)
    li      t0, CRYPTO_KZG_CHALLENGE_SCRATCH
    sd      t0, 0(a2)
    call    crypto_kzg_challenge
    mv      a0, s1
    mv      a1, s6
    mv      a2, s7
    addi    a3, s7, (KP_WORK - KP_Z)
    addi    a4, s7, (KP_POINT - KP_Z)
    addi    a5, s7, (KP_Y - KP_Z)
    call    crypto_kzg_proof_impl
    G2      crypto_bls_g1_compress, s7, (KP_POINT - KP_Z), s5, 0
    li      a0, CRYPTO_OK
9:  LEAVE   0
8:  li      a0, CRYPTO_BUFFER_TOO_SMALL
    LEAVE   0
7:  li      a0, CRYPTO_KZG_INVALID_COMMITMENT
    LEAVE   0
END_FUNCTION crypto_kzg_compute_blob_kzg_proof

/* crypto_kzg_verify_blob_kzg_proof(settings, blob, commitment, proof, scratch, valid) -> status: verifyBlobKzgProof. */
.set VB_AREA, 131072
.set VB_WORK, 138240
FUNCTION crypto_kzg_verify_blob_kzg_proof
    ENTER   0
    mv      s1, a0
    mv      s2, a1
    mv      s3, a2
    mv      s4, a3
    mv      s5, a4
    mv      s6, a5
    li      t0, CRYPTO_KZG_SCRATCH
    ld      t1, 0(s5)
    bltu    t1, t0, 8f
    addi    s7, s5, 8
    li      t0, VB_AREA
    add     s8, s7, t0
    C2      crypto_kzg_validate_g1, s3, 0, s8, VI_C
    bnez    a0, 5f
    mv      a2, s7
    mv      a0, s2
    lla     a1, .Lkzg_order_4096
    call    crypto_kzg_blob_to_poly
    bnez    a0, 9f
    addi    a3, s8, VI_Z                    # z = the challenge, y = p(z)
    mv      a0, s2
    mv      a1, s3
    li      t0, VB_WORK
    add     a2, s7, t0
    li      t0, CRYPTO_KZG_CHALLENGE_SCRATCH
    sd      t0, 0(a2)
    call    crypto_kzg_challenge
    addi    a3, s8, VI_Y
    mv      a1, s7
    addi    a0, s8, VI_Z
    li      t0, VB_WORK
    add     a2, s7, t0
    li      a4, 393216                      /* scratch size */
    sd      a4, 0(a2)
    call    crypto_kzg_evaluate
    C2      crypto_kzg_validate_g1, s4, 0, s8, VI_P
    bnez    a0, 6f
    li      t0, CRYPTO_KZG_SETTINGS_G2_MONOMIAL + BLS_G2
    add     a0, s1, t0
    mv      a1, s8
    mv      a2, s6
    call    crypto_kzg_verify_impl
    li      a0, CRYPTO_OK
9:  LEAVE   0
8:  li      a0, CRYPTO_BUFFER_TOO_SMALL
    LEAVE   0
5:  li      a0, CRYPTO_KZG_INVALID_COMMITMENT
    LEAVE   0
6:  li      a0, CRYPTO_KZG_INVALID_PROOF
    LEAVE   0
END_FUNCTION crypto_kzg_verify_blob_kzg_proof

/*
 * crypto_kzg_verify_blob_kzg_proof_batch(settings, blobs, commitments, proofs,
 * scratch, valid) -> status: verifyBlobKzgProofBatch, then verifyKzgProofBatch.
 * work: the polynomial, the work of the evaluation and the challenges, the
 * fixed points, then the arrays of the n entries and the work of the sums.
 * The arrays: CG s9, PG s10, ZS s11, YS s0, then RP, ZR, CM, the data and
 * the work of the sums on the stack.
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
.set VBS_RP, 0
.set VBS_ZR, 8
.set VBS_CM, 16
.set VBS_DATA, 24
.set VBS_MSM, 32
.set VBS_SIZE, 48
FUNCTION crypto_kzg_verify_blob_kzg_proof_batch
    ENTER   VBS_SIZE
    mv      s1, a0                          # settings
    mv      s5, a4                          # scratch, then work
    mv      s6, a5                          # valid
    ld      s7, CRYPTO_KZG_LIST_COUNT(a1)   # n
    KZG_SCRATCH_CHECK s5, s7, 8f
    ld      t0, CRYPTO_KZG_LIST_COUNT(a2)
    bne     t0, s7, 4f
    ld      t0, CRYPTO_KZG_LIST_COUNT(a3)
    bne     t0, s7, 4f
    ld      t0, CRYPTO_KZG_LIST_OFFSET(a1)
    add     s2, a1, t0                      # the blobs
    ld      t0, CRYPTO_KZG_LIST_OFFSET(a2)
    add     s3, a2, t0                      # the commitments
    ld      t0, CRYPTO_KZG_LIST_OFFSET(a3)
    add     s4, a3, t0                      # the proofs
    addi    s5, s5, 8
    li      t0, VBB_ARR                     # the arrays
    add     s9, s5, t0
    li      t0, BLS_G1
    mul     t1, s7, t0                      # 144 n
    slli    t2, s7, 5                       # 32 n
    add     s10, s9, t1
    add     s11, s10, t1
    add     s0, s11, t2
    add     t0, s0, t2
    sd      t0, VBS_RP(sp)
    add     t0, t0, t2
    sd      t0, VBS_ZR(sp)
    add     t0, t0, t2
    sd      t0, VBS_CM(sp)
    add     t0, t0, t1
    sd      t0, VBS_DATA(sp)
    li      t3, 160                         # the data: 24 + 32 + 160 n, then the digest
    mul     t3, t3, s7
    add     t0, t0, t3
    addi    t0, t0, 24 + 32 + 32
    sd      t0, VBS_MSM(sp)
    li      s8, 0                           # each triple: commitment, blob, proof
1:  bgeu    s8, s7, 2f
    li      t0, 48
    mul     a0, s8, t0
    add     a0, s3, a0
    li      t0, BLS_G1
    mul     a1, s8, t0
    add     a1, s9, a1
    call    crypto_kzg_validate_g1
    bnez    a0, 5f
    mv      a2, s5
    slli    a0, s8, 17
    add     a0, s2, a0
    lla     a1, .Lkzg_order_4096
    call    crypto_kzg_blob_to_poly
    bnez    a0, 9f
    slli    a3, s8, 5                       # z_i = the challenge
    add     a3, s11, a3
    slli    a0, s8, 17
    add     a0, s2, a0
    li      t0, 48
    mul     a1, s8, t0
    add     a1, s3, a1
    li      t0, VBB_EVAL
    add     a2, s5, t0
    li      t0, CRYPTO_KZG_CHALLENGE_SCRATCH
    sd      t0, 0(a2)
    call    crypto_kzg_challenge
    slli    a3, s8, 5                       # y_i = p_i(z_i)
    add     a3, s0, a3
    mv      a1, s5
    slli    a0, s8, 5
    add     a0, s11, a0
    li      t0, VBB_EVAL
    add     a2, s5, t0
    li      a4, 393216                      /* scratch size */
    sd      a4, 0(a2)
    call    crypto_kzg_evaluate
    li      t0, 48
    mul     a0, s8, t0
    add     a0, s4, a0
    li      t0, BLS_G1
    mul     a1, s8, t0
    add     a1, s10, a1
    call    crypto_kzg_validate_g1
    bnez    a0, 6f
    addi    s8, s8, 1
    j       1b
2:  ld      a3, VBS_DATA(sp)                # r: computeVerifyKzgProofBatchChallenge
    li      t0, 160
    mul     t0, t0, s7
    addi    t1, t0, 32                      # count
    addi    t0, t0, 24 + 32                 # ByteList ends before the digest
    sd      t0, 0(a3)
    li      t0, 24
    sd      t0, 8(a3)
    sd      t1, 16(a3)
    lla     t1, 946f
    ld      t0, 0(t1)
    sd      t0, 24(a3)
    ld      t0, 8(t1)
    sd      t0, 32(a3)
    li      t0, 0x10                        # I2OSP(4096, 8)
    slli    t0, t0, 48
    sd      t0, 40(a3)
    mv      a4, s7                          # I2OSP(n, 8)
    STORE_BE64 a4, a3, 48, t0
    addi    s8, a3, 56                      # the next byte of the data
    li      a7, 0
    sd      a7, VBS_SIZE - 8(sp)
3:  ld      a7, VBS_SIZE - 8(sp)
    bgeu    a7, s7, 30f
    li      t0, 48                          # commitment, z, y, proof
    mul     a4, a7, t0
    add     a4, s3, a4
    li      a5, 48
    COPY_BYTES s8, a4, a5
    mv      a1, s8
    ld      a7, VBS_SIZE - 8(sp)
    slli    a0, a7, 5
    add     a0, s11, a0
    call    crypto_kzg_fr_to_bytes
    addi    a1, s8, 32
    ld      a7, VBS_SIZE - 8(sp)
    slli    a0, a7, 5
    add     a0, s0, a0
    call    crypto_kzg_fr_to_bytes
    addi    s8, s8, 64
    ld      a7, VBS_SIZE - 8(sp)
    li      t0, 48
    mul     a4, a7, t0
    add     a4, s4, a4
    li      a5, 48
    COPY_BYTES s8, a4, a5
    addi    a7, a7, 1
    sd      a7, VBS_SIZE - 8(sp)
    j       3b
30: ld      a0, VBS_DATA(sp)
    mv      a1, s8                          # the digest, after the data
    CALL_GLOBAL crypto_sha256
    li      t0, VBB_R
    add     a1, s5, t0
    mv      a0, s8
    call    crypto_kzg_fr_from_digest
    beqz    s7, 32f                         # r^i: computePowers
    ld      s8, VBS_RP(sp)
    SET_FR_ONE s8, 0
    li      a7, 1
    sd      a7, VBS_SIZE - 8(sp)
31: ld      a7, VBS_SIZE - 8(sp)
    bgeu    a7, s7, 32f
    slli    a2, a7, 5
    add     a2, s8, a2
    addi    a0, a2, -32
    li      t0, VBB_R
    add     a1, s5, t0
    call    crypto_kzg_fr_mul
    ld      a7, VBS_SIZE - 8(sp)
    addi    a7, a7, 1
    sd      a7, VBS_SIZE - 8(sp)
    j       31b
32: li      t0, VBB_L1                      # the sum of r^i proof_i
    add     a0, s5, t0
    mv      a1, s10
    ld      a2, VBS_RP(sp)
    mv      a3, s7
    ld      a4, VBS_MSM(sp)
    KZG_LINCOMB
    li      s8, 0                           # z_i r^i
33: bgeu    s8, s7, 34f
    slli    t1, s8, 5
    ld      a2, VBS_ZR(sp)
    add     a2, a2, t1
    add     a0, s11, t1
    ld      a1, VBS_RP(sp)
    add     a1, a1, t1
    call    crypto_kzg_fr_mul
    addi    s8, s8, 1
    j       33b
34: li      t0, VBB_L2                      # the sum of z_i r^i proof_i
    add     a0, s5, t0
    mv      a1, s10
    ld      a2, VBS_ZR(sp)
    mv      a3, s7
    ld      a4, VBS_MSM(sp)
    KZG_LINCOMB
    li      t0, VBB_K                       # C_i - [y_i]
    add     s2, s5, t0                      # the blobs are done: s2 is the k area
    li      s8, 0
35: bgeu    s8, s7, 36f
    addi    a1, s2, (VBB_TMP - VBB_K)
    slli    a0, s8, 5
    add     a0, s0, a0
    call    crypto_kzg_fr_neg
    C2      crypto_kzg_fr_canonical, s2, (VBB_TMP - VBB_K), s2, 0
    G1_GEN  s2, (VBB_TMP - VBB_K)
    C3      crypto_bls_g1_mul, s2, (VBB_TMP - VBB_K), s2, 0, s2, (VBB_PAIRS - VBB_K)
    li      t0, BLS_G1
    mul     t1, s8, t0
    add     a0, s9, t1
    addi    a1, s2, (VBB_PAIRS - VBB_K)
    ld      a2, VBS_CM(sp)
    add     a2, a2, t1
    CALL_GLOBAL crypto_bls_g1_add
    addi    s8, s8, 1
    j       35b
36: li      t0, VBB_L3                      # the sum of r^i (C_i - [y_i])
    add     a0, s5, t0
    ld      a1, VBS_CM(sp)
    ld      a2, VBS_RP(sp)
    mv      a3, s7
    ld      a4, VBS_MSM(sp)
    KZG_LINCOMB
    li      t0, VBB_PAIRS                   # the pairs
    add     s8, s5, t0
    li      t0, 2
    sd      t0, 0(s8)
    li      t0, VBB_L1
    add     t0, s5, t0
    COPY    s8, 8, t0, 0, BLS_G1
    addi    a1, s8, 152                     # -[s]
    li      t0, CRYPTO_KZG_SETTINGS_G2_MONOMIAL + BLS_G2
    add     a0, s1, t0
    call    crypto_bls_g2_neg
    li      t0, VBB_L3
    add     a0, s5, t0
    li      t0, VBB_L2
    add     a1, s5, t0
    addi    a2, s8, 440
    CALL_GLOBAL crypto_bls_g1_add
    G2_GEN  s8, 584
    mv      a0, s8
    li      t0, VBB_PW
    add     a1, s5, t0
    mv      a2, s6
    # Release dead locals for the pairing call. Keep only the saved registers.
    addi    sp, sp, VBS_SIZE
    UNWIND_FREE VBS_SIZE
    call    crypto_bls_pairing_check
    addi    sp, sp, -VBS_SIZE
    UNWIND_ALLOC VBS_SIZE
    li      a0, CRYPTO_OK
9:  LEAVE   VBS_SIZE
8:  li      a0, CRYPTO_BUFFER_TOO_SMALL
    LEAVE   VBS_SIZE
4:  li      a0, CRYPTO_KZG_LENGTH_MISMATCH
    LEAVE   VBS_SIZE
5:  li      a0, CRYPTO_KZG_INVALID_COMMITMENT
    LEAVE   VBS_SIZE
6:  li      a0, CRYPTO_KZG_INVALID_PROOF
    LEAVE   VBS_SIZE
END_FUNCTION crypto_kzg_verify_blob_kzg_proof_batch
    .space 44  /* Keep the checked G1 FFT placement. */

/* ---------------------------------------------------------------- Cells (Cells.lean, Fft.lean) */

/*
 * crypto_kzg_g1_fft(vals, n, roots): the FFT in G1 of the n points at
 * vals, in place (fftG1): the butterflies of fftG1Vector, in the order of
 * fftFieldIter: the bit-reversal permutation, then for each pair the
 * product t of the second point by its root, and the pair (l + t, l - t).
 * n points to the order, a power of two. The stack holds two temporary
 * points and a scalar. Return status zero.
 */
.set GF_T, 0
.set GF_N, 144
.set GF_K, 288
LOCAL_FUNCTION crypto_kzg_g1_fft
    ENTER   320
    mv      s1, a0
    ld      s2, 0(a1)
    mv      s3, a2
    lla     a2, 986f
    call    crypto_kzg_bit_reversal
    li      s5, 1                           # h
    srli    s6, s2, 1                       # m
1:  beqz    s6, 9f
    li      s7, 0                           # pair j < n / 2
2:  addi    t2, s5, -1
    and     t2, s7, t2                      # r = j mod h
    add     t0, s7, s7
    sub     t0, t0, t2                      # i1 = 2*j - r
    add     t1, t0, s5                      # i2 = i1 + h
    li      t3, BLS_G1
    mul     s8, t0, t3
    add     s8, s1, s8                      # the points
    mul     s9, t1, t3
    add     s9, s1, s9
    mul     t4, s6, t2                      # root m r
    addi    a1, sp, GF_K
    slli    a0, t4, 5
    add     a0, s3, a0
    call    crypto_kzg_fr_canonical
    C3      crypto_bls_g1_mul, s9, 0, sp, GF_K, sp, GF_T
    G2      crypto_bls_g1_neg, sp, GF_T, sp, GF_N
    G3      crypto_bls_g1_add, s8, 0, sp, GF_N, s9, 0       # l - t
    G3      crypto_bls_g1_add, s8, 0, sp, GF_T, sp, GF_N     # l + t
    addi    t0, sp, GF_N
    addi    t1, t0, BLS_G1
3:  ld      a0, 0(t0)
    sd      a0, 0(s8)
    addi    t0, t0, 8
    addi    s8, s8, 8
    bltu    t0, t1, 3b
    addi    s7, s7, 1
    srli    t0, s2, 1
    bltu    s7, t0, 2b
    add     s5, s5, s5
    srli    s6, s6, 1
    j       1b
9:  li      a0, 0
    LEAVE   320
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
.set FK_MSM, 548864
LOCAL_FUNCTION crypto_kzg_fk20
    ENTER   0
    mv      s1, a0
    mv      s2, a1
    mv      s3, a2
    mv      s4, a3
    mv      s5, a4
    mv      a0, s2
    addi    a1, s3, FK_EXT
    li      a2, 262144
    add     a2, a2, a1
    mv      a3, s4
    call    crypto_kzg_extended_cells
    li      t0, FK_H
    add     s6, s3, t0
    li      s7, 1                           # d
1:  addi    t1, s7, -1                      # H_d, in entry d - 1
    li      t0, BLS_G1
    mul     a0, t1, t0
    add     a0, s6, a0
    li      t0, CRYPTO_KZG_SETTINGS_G1_MONOMIAL
    add     a1, s1, t0
    slli    a2, s7, 11                      # coeff[64 d]
    add     a2, s2, a2
    slli    a3, s7, 6                       # 4096 - 64 d points
    li      t0, 4096
    sub     a3, t0, a3
    li      t0, FK_MSM
    add     a4, s3, t0
    KZG_LINCOMB
    addi    s7, s7, 1
    li      t0, 64
    bltu    s7, t0, 1b
    li      s7, 63                          # padding
2:  li      t0, BLS_G1
    mul     a4, s7, t0
    add     a4, s6, a4
    G1_ZERO a4, 0
    addi    s7, s7, 1
    li      t0, 128
    bltu    s7, t0, 2b
    li      t0, FK_R
    add     a0, s3, t0
    mv      a1, a0
    lla     a0, .Lkzg_order_128
    call    crypto_kzg_roots_of_unity
    mv      a0, s6
    lla     a1, 982f
    li      t0, FK_R
    add     a2, s3, t0
    call    crypto_kzg_g1_fft
    mv      a0, s6
    lla     a1, 982f
    lla     a2, 986f
    call    crypto_kzg_bit_reversal
    li      s7, 0
3:  li      t0, BLS_G1
    mul     a0, s7, t0
    add     a0, s6, a0
    li      t0, 48
    mul     a1, s7, t0
    add     a1, s5, a1
    CALL_GLOBAL crypto_bls_g1_compress
    addi    s7, s7, 1
    li      t0, 128
    bltu    s7, t0, 3b
    LEAVE   0
END_FUNCTION crypto_kzg_fk20

    .p2align 3
998:                                        /* G1.zero in Montgomery form */
    .rept 2
    .quad   0x760900000002FFFD, 0xEBF4000BC40C0002, 0x5F48985753C758BA
    .quad   0x77CE585370525745, 0x5C071A97A256EC6D, 0x15F65EC3FA80E493
    .endr
    .quad   0, 0, 0, 0, 0, 0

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
    ld      t0, CQ_M(a0)
    ld      t1, CQ_N(a0)
    li      t2, 48
    mul     t0, t0, t2
    li      t2, 2112
    mul     t1, t1, t2
    add     t0, t0, t1
    addi    t0, t0, 112
    ld      t1, 0(a1)
    mv      t2, a0
    mv      a0, a2
    addi    a2, a1, 8
    mv      a1, t2
    bgeu    t1, t0, 7f
    li      a0, CRYPTO_BUFFER_TOO_SMALL
    ret
    .p2align 4
7:
    ENTER   0
    mv      s1, a0
    mv      s2, a1
    mv      s3, a2
    ld      s4, CQ_M(s2)
    ld      s5, CQ_N(s2)
    li      t0, 48                          # count = 48 + 48 m + 2112 n
    mul     t1, s4, t0
    li      t0, 2112
    mul     t2, s5, t0
    add     t1, t1, t2
    addi    t1, t1, 48
    sd      t1, 16(s3)
    addi    t0, t1, 24                      # extent of the SHA input
    sd      t0, 0(s3)
    li      t0, 24
    sd      t0, 8(s3)
    lla     t1, 947f
    ld      t0, 0(t1)
    sd      t0, 24(s3)
    ld      t0, 8(t1)
    sd      t0, 32(s3)
    li      t0, 0x10                        # I2OSP(4096, 8)
    slli    t0, t0, 48
    sd      t0, 40(s3)
    li      t0, 0x40                        # I2OSP(64, 8)
    slli    t0, t0, 56
    sd      t0, 48(s3)
    STORE_BE64 s4, s3, 56, t0
    STORE_BE64 s5, s3, 64, t0
    addi    s6, s3, 72
    li      s7, 0                           # the commitments
1:  bgeu    s7, s4, 2f
    ld      t1, CQ_COMMITMENTS(s2)
    slli    t2, s7, 3
    add     t1, t1, t2
    ld      a4, 0(t1)
    li      a5, 48
    COPY_BYTES s6, a4, a5
    addi    s7, s7, 1
    j       1b
2:  li      s7, 0                           # the cells
3:  bgeu    s7, s5, 5f
    slli    t2, s7, 3
    ld      t1, CQ_CIDX(s2)
    add     t1, t1, t2
    ld      a4, 0(t1)
    STORE_BE64 a4, s6, 0, t0
    ld      t1, CQ_IDX(s2)
    add     t1, t1, t2
    ld      a4, 0(t1)
    STORE_BE64 a4, s6, 8, t0
    addi    s6, s6, 16
    ld      a4, CQ_CELLS(s2)
    slli    t1, s7, 11
    add     a4, a4, t1
    li      a5, 2048
    COPY_BYTES s6, a4, a5
    ld      a4, CQ_PROOFS(s2)
    li      t0, 48
    mul     t1, s7, t0
    add     a4, a4, t1
    li      a5, 48
    COPY_BYTES s6, a4, a5
    addi    s7, s7, 1
    j       3b
5:  mv      a0, s3
    mv      a1, s6                          # the digest, after the data
    CALL_GLOBAL crypto_sha256
    mv      a1, s1
    mv      a0, s6
    call    crypto_kzg_fr_from_digest
    LEAVE   0
END_FUNCTION crypto_kzg_cell_challenge

/*
 * crypto_kzg_check_cell_indices(indices, n) -> status: CRYPTO_KZG_CELL_INDEX
 * when one of the n u64 values is 128 or more. Both arguments are pointers.
 */
LOCAL_FUNCTION crypto_kzg_check_cell_indices
    UNWIND_END_PROLOGUE
    ld      a1, 0(a1)
    beqz    a1, 2f
    li      t1, CRYPTO_KZG_CELLS_PER_EXT_BLOB
1:  ld      t0, 0(a0)
    bgeu    t0, t1, 8f
    addi    a0, a0, 8
    addi    a1, a1, -1
    bnez    a1, 1b
2:  li      a0, CRYPTO_OK
    ret
8:  li      a0, CRYPTO_KZG_CELL_INDEX
    ret
END_FUNCTION crypto_kzg_check_cell_indices

/*
 * crypto_kzg_compute_verify_cell_kzg_proof_batch_challenge(commitments,
 * commitment_indices, cell_indices, cells, proofs, scratch, challenge) ->
 * status: computeVerifyCellKzgProofBatchChallengeExport.
 */
.set VQ_REQ, 0
.set VQ_FR, 64
.set VQ_POINT, 96
.set VQ_EVALS, 240
.set VQ_PTRS, 2288
FUNCTION crypto_kzg_compute_verify_cell_kzg_proof_batch_challenge
    ENTER   0
    mv      s1, a0                          # commitments
    mv      s2, a1                          # commitment indices
    mv      s3, a2                          # cell indices
    mv      s4, a3                          # cells
    mv      s5, a4                          # proofs
    mv      s6, a5                          # scratch, then work
    mv      s7, a6                          # challenge
    ld      s8, CRYPTO_KZG_LIST_COUNT(s1)   # m
    ld      s9, CRYPTO_KZG_LIST_COUNT(s2)   # n
    add     t2, s8, s9
    # Count complete 8192-byte blocks so the byte requirement cannot wrap.
    mv      t0, t2
    addi    t0, t0, (CRYPTO_KZG_SCRATCH >> 13)
    ld      t1, 0(s6)
    srli    t1, t1, 13
    bltu    t1, t0, 8f
    addi    s6, s6, 8
    ld      t0, CRYPTO_KZG_LIST_COUNT(s3)
    bne     t0, s9, 4f
    ld      t0, CRYPTO_KZG_LIST_COUNT(s4)
    bne     t0, s9, 4f
    ld      t0, CRYPTO_KZG_LIST_COUNT(s5)
    bne     t0, s9, 4f
    .irp r, s1, s2, s3, s4, s5
    ld      t0, CRYPTO_KZG_LIST_OFFSET(\r)
    add     \r, \r, t0
    .endr
    sd      s8, VQ_REQ+CQ_M(s6)             # the request
    li      t0, VQ_PTRS
    add     t0, s6, t0
    sd      t0, VQ_REQ+CQ_COMMITMENTS(s6)
    sd      s9, VQ_REQ+CQ_N(s6)
    sd      s2, VQ_REQ+CQ_CIDX(s6)
    sd      s3, VQ_REQ+CQ_IDX(s6)
    sd      s4, VQ_REQ+CQ_CELLS(s6)
    sd      s5, VQ_REQ+CQ_PROOFS(s6)
    li      s10, 0                          # each commitment
1:  bgeu    s10, s8, 2f
    li      t0, 48
    mul     a0, s10, t0
    add     a0, s1, a0
    slli    t1, s10, 3
    li      t2, VQ_PTRS
    add     t2, s6, t2
    add     t1, t2, t1
    sd      a0, 0(t1)
    addi    a1, s6, VQ_POINT
    call    crypto_kzg_validate_g1
    bnez    a0, 5f
    addi    s10, s10, 1
    j       1b
2:  li      t1, 0                           # each commitment index
21: bgeu    t1, s9, 22f
    slli    t2, t1, 3
    add     t2, s2, t2
    ld      t2, 0(t2)
    bgeu    t2, s8, 6f
    addi    t1, t1, 1
    j       21b
22: mv      a0, s3                          # the cell indices
    addi    a1, s6, VQ_REQ+CQ_N
    call    crypto_kzg_check_cell_indices
    bnez    a0, 9f
    li      s10, 0                          # each proof
3:  bgeu    s10, s9, 31f
    li      t0, 48
    mul     a0, s10, t0
    add     a0, s5, a0
    addi    a1, s6, VQ_POINT
    call    crypto_kzg_validate_g1
    bnez    a0, 7f
    addi    s10, s10, 1
    j       3b
31: li      s10, 0                          # each cell
32: bgeu    s10, s9, 33f
    addi    a2, s6, VQ_EVALS
    slli    a0, s10, 11
    add     a0, s4, a0
    lla     a1, .Lkzg_order_64
    call    crypto_kzg_blob_to_poly
    bnez    a0, 9f
    addi    s10, s10, 1
    j       32b
33: addi    a0, s6, VQ_REQ
    li      t0, VQ_PTRS
    add     a1, s6, t0
    slli    t0, s8, 3
    add     a1, a1, t0
    addi    a2, s6, VQ_FR
    ld      t0, CQ_M(a0)
    ld      t1, CQ_N(a0)
    li      t2, 48
    mul     t0, t0, t2
    li      t2, 2112
    mul     t1, t1, t2
    add     t0, t0, t1
    addi    t0, t0, 112
    sd      t0, 0(a1)
    call    crypto_kzg_cell_challenge
    bnez    a0, 9f
    C2      crypto_kzg_fr_to_bytes, s6, VQ_FR, s7, 0
    li      a0, CRYPTO_OK
9:  LEAVE   0
8:  li      a0, CRYPTO_BUFFER_TOO_SMALL
    LEAVE   0
4:  li      a0, CRYPTO_KZG_LENGTH_MISMATCH
    LEAVE   0
5:  li      a0, CRYPTO_KZG_INVALID_COMMITMENT
    LEAVE   0
6:  li      a0, CRYPTO_KZG_COMMITMENT_INDEX
    LEAVE   0
7:  li      a0, CRYPTO_KZG_INVALID_PROOF
    LEAVE   0
END_FUNCTION crypto_kzg_compute_verify_cell_kzg_proof_batch_challenge

/*
 * crypto_kzg_interpolate(values, shift, basis) -> status
 * Interpolate one cell in place. The basis contains the 64 forward roots
 * followed by the inverse coset shift.
 */
.set IP_H, 2048
LOCAL_FUNCTION crypto_kzg_interpolate
    ENTER   0
    mv      s1, a0
    mv      s3, a1
    mv      s2, a2
    mv      a1, s2
    lla     a0, .Lkzg_order_64
    call    crypto_kzg_roots_of_unity
    mv      a0, s1
    lla     a1, 981f
    lla     a2, 985f
    call    crypto_kzg_bit_reversal
    mv      a0, s1
    lla     a1, 981f
    mv      a2, s2
    lla     a3, 988b
    call    crypto_kzg_fft
    mv      a0, s3
    li      t0, IP_H
    add     a1, s2, t0
    call    crypto_kzg_fr_inverse
    mv      a0, s1
    lla     a1, 981f
    li      t0, IP_H
    add     a2, s2, t0
    call    crypto_kzg_shift_vals
    LEAVE   0
END_FUNCTION crypto_kzg_interpolate

/*
 * crypto_kzg_verify_cell_kzg_proof_batch(settings, commitments, cell_indices,
 * cells, proofs, scratch, valid) -> status: verifyCellKzgProofBatch, then
 * verifyCellKzgProofBatchImpl.
 */
.set VC_DOMAIN, 0
.set VC_R, 262144
.set VC_K, 262176
.set VC_E, 262208
.set VC_SUM, 262240
.set VCS_INTERP, 104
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
.set VCS_SUM, 112
.set VCS_MUL, 144
.set VCS_SIZE, 176
FUNCTION crypto_kzg_verify_cell_kzg_proof_batch
    ENTER   VCS_SIZE
    mv      s1, a0                          # settings
    mv      s2, a1                          # commitments
    mv      s3, a2                          # cell indices
    mv      s4, a3                          # cells
    mv      s5, a4                          # proofs
    mv      s6, a5                          # scratch, then work
    mv      s7, a6                          # valid
    ld      s8, CRYPTO_KZG_LIST_COUNT(s2)   # n
    # Compare in whole scratch units. A valid 48-byte commitment stride
    # bounds n + 256 even when the required byte count exceeds 64 bits.
    ld      t1, 0(s6)
    srli    t1, t1, 13
    addi    t0, s8, (CRYPTO_KZG_SCRATCH >> 13)
    bltu    t1, t0, 8f
    addi    s6, s6, 8
    ld      t0, CRYPTO_KZG_LIST_COUNT(s4)
    bne     t0, s8, 4f
    ld      t0, CRYPTO_KZG_LIST_COUNT(s5)
    bne     t0, s8, 4f
    ld      t0, CRYPTO_KZG_LIST_COUNT(s3)
    bne     t0, s8, 4f
    addi    a1, s3, CRYPTO_KZG_LIST_COUNT
    .irp r, s2, s3, s4, s5
    ld      t0, CRYPTO_KZG_LIST_OFFSET(\r)
    add     \r, \r, t0
    .endr
    mv      a0, s3
    call    crypto_kzg_check_cell_indices
    bnez    a0, 9f
    li      t0, VC_ARR                      # the arrays
    add     t0, s6, t0
    slli    t1, s8, 3                       # 8 n
    slli    t2, s8, 5                       # 32 n
    li      t3, BLS_G1
    mul     t3, t3, s8                      # 144 n
    sd      t0, VCS_CPTR(sp)
    add     t0, t0, t1
    sd      t0, VCS_CIDX(sp)
    add     t0, t0, t1
    sd      t0, VCS_CG(sp)
    add     t0, t0, t3
    sd      t0, VCS_PG(sp)
    add     t0, t0, t3
    sd      t0, VCS_EV(sp)
    slli    t4, s8, 11
    add     t0, t0, t4
    sd      t0, VCS_RP(sp)
    add     t0, t0, t2
    sd      t0, VCS_WT(sp)
    add     t0, t0, t2
    sd      t0, VCS_SH(sp)
    add     t0, t0, t2
    sd      t0, VCS_WR(sp)
    add     t0, t0, t2
    sd      t0, VCS_DATA(sp)
    li      t4, 2160                        # the scratch: 112 + 48 m + 2112 n bytes, m <= n
    mul     t4, t4, s8
    add     t0, t0, t4
    addi    t0, t0, 112
    sd      t0, VCS_MSM(sp)
    li      s9, 0                           # each commitment: check, and keep the first of equal ones
    sd      zero, VCS_M(sp)
1:  bgeu    s9, s8, 20f
    li      t0, 48
    mul     s10, s9, t0
    add     s10, s2, s10                    # commitment k
    ld      t1, VCS_M(sp)
    li      t0, BLS_G1
    mul     a1, t1, t0
    ld      t0, VCS_CG(sp)
    add     a1, t0, a1
    mv      a0, s10
    call    crypto_kzg_validate_g1
    bnez    a0, 5f
    sd      zero, VCS_J(sp)                 # j: the kept commitment with these bytes
10: ld      a7, VCS_J(sp)
    ld      t1, VCS_M(sp)
    bgeu    a7, t1, 12f
    ld      a5, VCS_CPTR(sp)
    slli    a6, a7, 3
    add     a5, a5, a6
    ld      a5, 0(a5)
    EQUAL   a5, 0, s10, 0, 48
    beqz    t0, 13f
    ld      a7, VCS_J(sp)
    addi    a7, a7, 1
    sd      a7, VCS_J(sp)
    j       10b
12: ld      a5, VCS_CPTR(sp)                # a new one: j = m, m + 1
    slli    a6, a7, 3
    add     a5, a5, a6
    sd      s10, 0(a5)
    addi    a6, a7, 1
    sd      a6, VCS_M(sp)
13: ld      a7, VCS_J(sp)
    ld      a5, VCS_CIDX(sp)
    slli    a6, s9, 3
    add     a5, a5, a6
    sd      a7, 0(a5)
    addi    s9, s9, 1
    j       1b
20: li      s9, 0                           # each cell: cellToCosetEvals
2:  bgeu    s9, s8, 3f
    slli    t1, s9, 11
    ld      a2, VCS_EV(sp)
    add     a2, a2, t1
    add     a0, s4, t1
    lla     a1, .Lkzg_order_64
    call    crypto_kzg_blob_to_poly
    bnez    a0, 9f
    addi    s9, s9, 1
    j       2b
3:  li      s9, 0                           # each proof
30: bgeu    s9, s8, 31f
    li      t0, 48
    mul     a0, s9, t0
    add     a0, s5, a0
    li      t0, BLS_G1
    mul     a1, s9, t0
    ld      t0, VCS_PG(sp)
    add     a1, t0, a1
    call    crypto_kzg_validate_g1
    bnez    a0, 6f
    addi    s9, s9, 1
    j       30b
31: li      t0, VC_REQ                      # r
    add     s10, s6, t0
    ld      t0, VCS_M(sp)
    sd      t0, CQ_M(s10)
    ld      t0, VCS_CPTR(sp)
    sd      t0, CQ_COMMITMENTS(s10)
    sd      s8, CQ_N(s10)
    ld      t0, VCS_CIDX(sp)
    sd      t0, CQ_CIDX(s10)
    sd      s3, CQ_IDX(s10)
    sd      s4, CQ_CELLS(s10)
    sd      s5, CQ_PROOFS(s10)
    mv      a0, s10
    ld      a1, VCS_DATA(sp)
    li      t0, VC_R
    add     a2, s6, t0
    ld      t0, CQ_M(a0)
    ld      t1, CQ_N(a0)
    li      t2, 48
    mul     t0, t0, t2
    li      t2, 2112
    mul     t1, t1, t2
    add     t0, t0, t1
    addi    t0, t0, 112
    sd      t0, 0(a1)
    call    crypto_kzg_cell_challenge
    bnez    a0, 9f
    beqz    s8, 41f                         # r^k
    ld      s10, VCS_RP(sp)
    SET_FR_ONE s10, 0
    li      s9, 1
40: bgeu    s9, s8, 41f
    slli    a2, s9, 5
    add     a2, s10, a2
    addi    a0, a2, -32
    li      t0, VC_R
    add     a1, s6, t0
    call    crypto_kzg_fr_mul
    addi    s9, s9, 1
    j       40b
41: ld      s2, VCS_MSM(sp)                 # scratch is large enough for n, m <= n and 64
    sd      s8, VCS_MSM(sp)                 # reuse the pointer slot for the count
    slli    s4, s8, 5
    li      t0, 39208
    add     s4, s4, t0
    li      t0, VC_LL                       # LL = the sum of r^k proof_k
    add     a4, s6, t0
    ld      a0, VCS_PG(sp)
    ld      a1, VCS_RP(sp)
    addi    a2, sp, VCS_MSM
    mv      a3, s2
    sd      s4, 0(a3)
    call    crypto_kzg_g1_lincomb
    ld      a5, VCS_M(sp)                   # weights[i] = the sum of r^k over the cells of commitment i
    slli    a5, a5, 5
    ld      a3, VCS_WT(sp)
    beqz    a5, 43f
    ZERO_BYTES a3, a5
43: li      s9, 0
44: bgeu    s9, s8, 45f
    ld      t1, VCS_CIDX(sp)
    slli    t2, s9, 3
    add     t1, t1, t2
    ld      t1, 0(t1)
    slli    t1, t1, 5
    ld      s11, VCS_WT(sp)
    add     s11, s11, t1
    mv      a0, s11
    slli    t2, s9, 5
    ld      a1, VCS_RP(sp)
    add     a1, a1, t2
    addi    a2, sp, VCS_SUM
    call    crypto_kzg_fr_add
    mv      a1, s11
    .irp    i, 0, 8, 16, 24
    ld      a0, VCS_SUM+\i(sp)
    sd      a0, \i(a1)
    .endr
    addi    s9, s9, 1
    j       44b
45: li      t0, VC_RLC                      # RLC = the sum of weights[i] C_i
    add     a4, s6, t0
    ld      a0, VCS_CG(sp)
    ld      a1, VCS_WT(sp)
    addi    a2, sp, VCS_M
    mv      a3, s2
    sd      s4, 0(a3)
    call    crypto_kzg_g1_lincomb
    mv      a0, s6                          # the domain: rootsOfUnityBrp 8192
    mv      a1, a0
    lla     a0, .Lkzg_order_8192
    call    crypto_kzg_roots_of_unity
    mv      a0, s6
    lla     a1, 984f
    lla     a2, 985f
    call    crypto_kzg_bit_reversal
    li      s9, 0                           # shift_k = domain[64 cell index]
46: bgeu    s9, s8, 47f
    slli    t1, s9, 3
    add     t1, s3, t1
    ld      t1, 0(t1)
    slli    t1, t1, 11
    add     a4, s6, t1
    slli    t1, s9, 5
    ld      a3, VCS_SH(sp)
    add     a3, a3, t1
    li      a5, 32
    COPY_BYTES a3, a4, a5
    addi    s9, s9, 1
    j       46b
47: li      t0, VC_SUM                      # the sum of r^k I_k
    add     s10, s6, t0
    mv      a3, s10
    li      a5, 2048
    ZERO_BYTES a3, a5
    li      s9, 0
48: bgeu    s9, s8, 49f
    slli    t1, s9, 5
    ld      a1, VCS_SH(sp)
    add     a1, a1, t1
    slli    t1, s9, 11
    ld      a0, VCS_EV(sp)
    add     a0, a0, t1
    sd      a0, VCS_INTERP(sp)
    li      t0, VC_IW - VC_SUM
    add     a2, s10, t0
    call    crypto_kzg_interpolate
    li      s11, 0                          # sum += r^k interp
480: slli   t1, s11, 5
    ld      a0, VCS_INTERP(sp)
    add     a0, a0, t1
    slli    t2, s9, 5
    ld      a1, VCS_RP(sp)
    add     a1, a1, t2
    addi    a2, sp, VCS_MUL
    call    crypto_kzg_fr_mul
    slli    t1, s11, 5
    add     a0, s10, t1
    addi    a1, sp, VCS_MUL
    addi    a2, sp, VCS_SUM
    call    crypto_kzg_fr_add
    slli    t0, s11, 5
    add     t0, s10, t0
    mv      a1, t0
    .irp    i, 0, 8, 16, 24
    ld      a0, VCS_SUM+\i(sp)
    sd      a0, \i(a1)
    .endr
    addi    s11, s11, 1
    li      t0, 64
    bltu    s11, t0, 480b
    addi    s9, s9, 1
    j       48b
49: li      t0, VC_RLI                      # RLI = [the sum at s]
    add     a4, s6, t0
    li      t0, CRYPTO_KZG_SETTINGS_G1_MONOMIAL
    add     a0, s1, t0
    mv      a1, s10
    lla     a2, .Lkzg_order_64
    mv      a3, s2
    sd      s4, 0(a3)
    call    crypto_kzg_g1_lincomb
    li      t0, VC_K                        # r^k shift_k^64
    add     s10, s6, t0
    li      t0, 64                          # the exponent 64, at VC_E = VC_K + 32
    sd      t0, 32(s10)
    sd      zero, 40(s10)
    sd      zero, 48(s10)
    sd      zero, 56(s10)
    li      s9, 0
50: bgeu    s9, s8, 51f
    mv      a2, s10
    slli    t1, s9, 5
    ld      a0, VCS_SH(sp)
    add     a0, a0, t1
    addi    a1, s10, (VC_E - VC_K)
    call    crypto_kzg_fr_pow
    slli    t1, s9, 5
    ld      a2, VCS_WR(sp)
    add     a2, a2, t1
    ld      a0, VCS_RP(sp)
    add     a0, a0, t1
    mv      a1, s10
    call    crypto_kzg_fr_mul
    addi    s9, s9, 1
    j       50b
51: li      t0, VC_RLP                      # RLP = the sum of r^k shift_k^64 proof_k
    add     a4, s6, t0
    ld      a0, VCS_PG(sp)
    ld      a1, VCS_WR(sp)
    addi    a2, sp, VCS_MSM
    mv      a3, s2
    sd      s4, 0(a3)
    call    crypto_kzg_g1_lincomb
    li      t0, VC_PAIRS                    # the pairs: (LL, [s^64]), (RLC - RLI + RLP, -[1])
    add     s10, s6, t0
    li      t0, 2
    sd      t0, 0(s10)
    li      t0, VC_LL
    add     t0, s6, t0
    COPY    s10, 8, t0, 0, BLS_G1
    li      t0, CRYPTO_KZG_SETTINGS_G2_MONOMIAL + 64 * BLS_G2
    add     t0, s1, t0
    COPY    s10, 152, t0, 0, BLS_G2
    li      t0, VC_RLI
    add     a0, s6, t0
    # Stage two disjoint G1 temporaries in the not-yet-written second G2 slot.
    addi    a1, s10, 584
    CALL_GLOBAL crypto_bls_g1_neg
    li      t0, VC_RLC
    add     a0, s6, t0
    addi    a1, s10, 584
    addi    a2, s10, 728
    CALL_GLOBAL crypto_bls_g1_add
    addi    a0, s10, 728
    li      t0, VC_RLP
    add     a1, s6, t0
    addi    a2, s10, 440
    CALL_GLOBAL crypto_bls_g1_add
    addi    a1, s10, 584
    li      t0, CRYPTO_KZG_SETTINGS_G2_MONOMIAL
    add     a0, s1, t0
    call    crypto_bls_g2_neg
    mv      a0, s10
    li      t0, VC_PW
    add     a1, s6, t0
    mv      a2, s7
    # Release dead locals for the pairing call. Keep only the saved registers.
    addi    sp, sp, VCS_SIZE
    UNWIND_FREE VCS_SIZE
    call    crypto_bls_pairing_check
    addi    sp, sp, -VCS_SIZE
    UNWIND_ALLOC VCS_SIZE
    li      a0, CRYPTO_OK
9:  LEAVE   VCS_SIZE
8:  li      a0, CRYPTO_BUFFER_TOO_SMALL
    j       9b
4:  li      a0, CRYPTO_KZG_LENGTH_MISMATCH
    j       9b
5:  li      a0, CRYPTO_KZG_INVALID_COMMITMENT
    j       9b
6:  li      a0, CRYPTO_KZG_INVALID_PROOF
    j       9b
END_FUNCTION crypto_kzg_verify_cell_kzg_proof_batch
    .space 4  /* Keep the recovery entry in place. */

/*
 * crypto_kzg_recover_cells_and_kzg_proofs(settings, cell_indices, cells,
 * scratch, recovered_cells, recovered_proofs) -> status:
 * recoverCellsAndKzgProofs: the checks, recoverPolynomialcoeff, then the
 * cells and proofs of crypto_kzg_fk20. The stack holds the count of the
 * missing cells done.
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

/* Preserve the checked displacement to the shared BLS and Fr literals. */
    .space  8
.p2align 3
.Lkzg_order_64:
    .quad 64
.Lkzg_order_128:
    .quad 128
.Lkzg_order_4096:
    .quad 4096
.Lkzg_order_8192:
    .quad 8192

    /* Keep the linked constant pool fixed after call relaxation. */
    .org    crypto_kzg_fr_mul + 0x4320

/* ---------------------------------------------------------------- Constants */

/*
 * Every constant has a size that is a multiple of 8, with explicit zero
 * padding after a string: under linker relaxation, an alignment directive
 * after data of odd size cannot be padded.
 */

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
    .zero   7
/* the DST of the signatures (Signatures.lean DST), as a ByteList: size, offset, count, bytes */
931:
    .quad   72, 24, 43
    .ascii  "BLS_SIG_BLS12381G2_XMD:SHA-256_SSWU_RO_POP_"
    .zero   5
/* Fp12.frobeniusCoeff g = (1 + u)^((p - 1) / 6): g^0 to g^5, Montgomery form */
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
932:
    .short  0, 0, 96, 2, 192, 4, 288, 1, 384, 3, 480, 5

# Leaf selection for G1 addition. a0/a1 are the inputs, a2 the output and
# a3 the parent workspace. The same five candidates are read for each word.
LOCAL_FUNCTION crypto_bls_g1_add_select
    UNWIND_END_PROLOGUE
    mv      a3, a2
    addi    a2, a2, GA_X
    EQUAL   a3, GA_S1, a3, GA_S2, 48
    seqz    a4, t0
    neg     a4, a4
    EQUAL   a3, GA_U1, a3, GA_U2, 48
    seqz    a5, t0
    neg     a5, a5
    IS_ZERO a1, 96, 48
    seqz    a6, t0
    neg     a6, a6
    IS_ZERO a0, 96, 48
    seqz    a7, t0
    neg     a7, a7

    lla     t4, 900b
    addi    t4, t4, BLS_FP_RECORD_ONE
    addi    t5, a3, GA_Z1Z1
    li      t2, 6
.Lg1_add_infinity:
    ld      t3, 0(t4)
    sd      t3, 0(t5)
    sd      t3, 48(t5)
    sd      zero, 96(t5)
    addi    t4, t4, 8
    addi    t5, t5, 8
    addi    t2, t2, -1
    bnez    t2, .Lg1_add_infinity

    mv      t4, a3
    li      t2, 18
.Lg1_add_select:
    ld      t0, GA_X(t4)
    ld      t1, GA_H(t4)
    ld      t3, GA_Z1Z1(t4)
    xor     t1, t1, t3
    and     t1, t1, a4
    xor     t3, t3, t1
    xor     t3, t3, t0
    and     t3, t3, a5
    xor     t0, t0, t3
    ld      t1, 0(a0)
    xor     t1, t1, t0
    and     t1, t1, a6
    xor     t0, t0, t1
    ld      t1, 0(a1)
    xor     t1, t1, t0
    and     t1, t1, a7
    xor     t0, t0, t1
    sd      t0, 0(a2)
    addi    t4, t4, 8
    addi    a0, a0, 8
    addi    a1, a1, 8
    addi    a2, a2, 8
    addi    t2, t2, -1
    bnez    t2, .Lg1_add_select
    li      a0, CRYPTO_OK
    ret
END_FUNCTION crypto_bls_g1_add_select

    .p2align 3
/* Temporary migration entry: (a, b, result) -> CRYPTO_OK; result is disjoint. */
LOCAL_FUNCTION crypto_bls_fp_add_standard
    UNWIND_END_PROLOGUE
    mv      t6, a0
    mv      a0, a2
    mv      a2, a1
    mv      a1, t6
    li      t2, 0                           # the sum in a3 to a7 and t0, carry t2
    ld      a3, 0(a1)
    ld      t1, 0(a2)
    ADDCARRY a3, t1, t2, t3
    ld      a4, 8(a1)
    ld      t1, 8(a2)
    ADDCARRY a4, t1, t2, t3
    ld      a5, 16(a1)
    ld      t1, 16(a2)
    ADDCARRY a5, t1, t2, t3
    ld      a6, 24(a1)
    ld      t1, 24(a2)
    ADDCARRY a6, t1, t2, t3
    ld      a7, 32(a1)
    ld      t1, 32(a2)
    ADDCARRY a7, t1, t2, t3
    ld      t0, 40(a1)
    ld      t1, 40(a2)
    ADDCARRY t0, t1, t2, t3
    lla     a1, 899f                        # the borrow of the sum - p, in t4
    li      t4, 0
    ld      t1, 0(a1)
    BORROWOF a3, t1, t4, t3, t5
    ld      t1, 8(a1)
    BORROWOF a4, t1, t4, t3, t5
    ld      t1, 16(a1)
    BORROWOF a5, t1, t4, t3, t5
    ld      t1, 24(a1)
    BORROWOF a6, t1, t4, t3, t5
    ld      t1, 32(a1)
    BORROWOF a7, t1, t4, t3, t5
    ld      t1, 40(a1)
    BORROWOF t0, t1, t4, t3, t5
    xori    t4, t4, 1                       # mask t2: all ones on a carry or no borrow
    or      t2, t2, t4
    neg     t2, t2
    li      t4, 0                           # the sum - (p and mask)
    ld      t1, 0(a1)
    and     t1, t1, t2
    SUBBORROW a3, t1, t4, t3, t5
    ld      t1, 8(a1)
    and     t1, t1, t2
    SUBBORROW a4, t1, t4, t3, t5
    ld      t1, 16(a1)
    and     t1, t1, t2
    SUBBORROW a5, t1, t4, t3, t5
    ld      t1, 24(a1)
    and     t1, t1, t2
    SUBBORROW a6, t1, t4, t3, t5
    ld      t1, 32(a1)
    and     t1, t1, t2
    SUBBORROW a7, t1, t4, t3, t5
    ld      t1, 40(a1)
    and     t1, t1, t2
    SUBBORROW t0, t1, t4, t3, t5
    sd      a3, 0(a0)
    sd      a4, 8(a0)
    sd      a5, 16(a0)
    sd      a6, 24(a0)
    sd      a7, 32(a0)
    sd      t0, 40(a0)
    li      a0, 0
    ret
END_FUNCTION crypto_bls_fp_add_standard
    .p2align 3
899:
    BLS_FP_MODULUS

    .p2align 3
/* Temporary migration entry: (a, b, result) -> CRYPTO_OK; result is disjoint. */
LOCAL_FUNCTION crypto_bls_fp_sub_standard
    UNWIND_END_PROLOGUE
    mv      t6, a0
    mv      a0, a2
    mv      a2, a1
    mv      a1, t6
    li      t2, 0                           # the difference in a3 to a7 and t0, borrow t2
    ld      a3, 0(a1)
    ld      t1, 0(a2)
    SUBBORROW a3, t1, t2, t3, t5
    ld      a4, 8(a1)
    ld      t1, 8(a2)
    SUBBORROW a4, t1, t2, t3, t5
    ld      a5, 16(a1)
    ld      t1, 16(a2)
    SUBBORROW a5, t1, t2, t3, t5
    ld      a6, 24(a1)
    ld      t1, 24(a2)
    SUBBORROW a6, t1, t2, t3, t5
    ld      a7, 32(a1)
    ld      t1, 32(a2)
    SUBBORROW a7, t1, t2, t3, t5
    ld      t0, 40(a1)
    ld      t1, 40(a2)
    SUBBORROW t0, t1, t2, t3, t5
    neg     t2, t2                          # all ones on a borrow
    lla     a1, 897f                        # + (p and mask)
    li      t4, 0
    ld      t1, 0(a1)
    and     t1, t1, t2
    ADDCARRY a3, t1, t4, t3
    ld      t1, 8(a1)
    and     t1, t1, t2
    ADDCARRY a4, t1, t4, t3
    ld      t1, 16(a1)
    and     t1, t1, t2
    ADDCARRY a5, t1, t4, t3
    ld      t1, 24(a1)
    and     t1, t1, t2
    ADDCARRY a6, t1, t4, t3
    ld      t1, 32(a1)
    and     t1, t1, t2
    ADDCARRY a7, t1, t4, t3
    ld      t1, 40(a1)
    and     t1, t1, t2
    ADDCARRY t0, t1, t4, t3
    sd      a3, 0(a0)
    sd      a4, 8(a0)
    sd      a5, 16(a0)
    sd      a6, 24(a0)
    sd      a7, 32(a0)
    sd      t0, 40(a0)
    li      a0, 0
    ret
END_FUNCTION crypto_bls_fp_sub_standard
    .p2align 3
897:
    BLS_FP_MODULUS

/* Staged standard entry, with its own multiplication body. */
    .p2align 3
LOCAL_FUNCTION crypto_bls_fp_mul_standard
    addi    sp, sp, -80
    UNWIND_ALLOC 80
    sd      s0, 0(sp)
    UNWIND_SAVE s0, 0
    sd      s1, 8(sp)
    UNWIND_SAVE s1, 8
    sd      s2, 16(sp)
    UNWIND_SAVE s2, 16
    sd      s3, 24(sp)
    UNWIND_SAVE s3, 24
    sd      s4, 32(sp)
    UNWIND_SAVE s4, 32
    sd      s5, 40(sp)
    UNWIND_SAVE s5, 40
    sd      s6, 48(sp)
    UNWIND_SAVE s6, 48
    sd      s7, 56(sp)
    UNWIND_SAVE s7, 56
    sd      s8, 64(sp)
    UNWIND_SAVE s8, 64
    UNWIND_END_PROLOGUE
    mv      t0, a0
    mv      a0, a2
    mv      a2, a1
    mv      a1, t0
    ld      a3, 0(a1)
    ld      a4, 8(a1)
    ld      a5, 16(a1)
    ld      a6, 24(a1)
    ld      a7, 32(a1)
    ld      s0, 40(a1)
    lla     s7, 898f
    li      t0, 0
    li      t1, 0
    li      t2, 0
    li      t3, 0
    li      t4, 0
    li      t5, 0
    li      s1, 0
    .irp off, 0, 8, 16, 24, 32, 40
    ld      t6, \off(a2)                    # T += a * b_i
    li      s6, 0
    MAC     t0, a3
    MAC     t1, a4
    MAC     t2, a5
    MAC     t3, a6
    MAC     t4, a7
    MAC     t5, s0
    add     s1, s1, s6
    sltu    s2, s1, s6
    ld      s3, BLS_FP_RECORD_INVERSE(s7)
    mul     s3, t0, s3                      # q = T0 * -p^-1 mod 2^64
    li      s6, 0                           # T = (T + q * p) / 2^64
    MACQ    t0, 0
    MACQ    t1, 8
    MACQ    t2, 16
    MACQ    t3, 24
    MACQ    t4, 32
    MACQ    t5, 40
    add     s1, s1, s6
    sltu    s4, s1, s6
    add     s2, s2, s4
    mv      t0, t1
    mv      t1, t2
    mv      t2, t3
    mv      t3, t4
    mv      t4, t5
    mv      t5, s1
    mv      s1, s2
    .endr
    li      s4, 0                           # T - p when T >= p: borrow s4
    SUBP    a3, t0, 0
    SUBP    a4, t1, 8
    SUBP    a5, t2, 16
    SUBP    a6, t3, 24
    SUBP    a7, t4, 32
    SUBP    s0, t5, 40
    sltu    s5, s1, s4                      # mask s5: all ones when T >= p
    addi    s5, s5, -1
    PICK    t0, a3
    PICK    t1, a4
    PICK    t2, a5
    PICK    t3, a6
    PICK    t4, a7
    PICK    t5, s0
    sd      t0, 0(a0)
    sd      t1, 8(a0)
    sd      t2, 16(a0)
    sd      t3, 24(a0)
    sd      t4, 32(a0)
    sd      t5, 40(a0)
    li      a0, CRYPTO_OK
    UNWIND_BEGIN_EPILOGUE
    ld      s0, 0(sp)
    UNWIND_RESTORE s0
    ld      s1, 8(sp)
    UNWIND_RESTORE s1
    ld      s2, 16(sp)
    UNWIND_RESTORE s2
    ld      s3, 24(sp)
    UNWIND_RESTORE s3
    ld      s4, 32(sp)
    UNWIND_RESTORE s4
    ld      s5, 40(sp)
    UNWIND_RESTORE s5
    ld      s6, 48(sp)
    UNWIND_RESTORE s6
    ld      s7, 56(sp)
    UNWIND_RESTORE s7
    ld      s8, 64(sp)
    UNWIND_RESTORE s8
    addi    sp, sp, 80
    UNWIND_FREE 80
    UNWIND_END_EPILOGUE
    ret
END_FUNCTION crypto_bls_fp_mul_standard
    /* A four-byte fetch of the final compressed return needs two more bytes. */
    .2byte  0

    .p2align 3
898:
    BLS_FP_MODULUS
    .quad   0x89F3FFFCFFFCFFFD

/* Standard ABI: disjoint point and result. */
.set GD_U, 48
LOCAL_FUNCTION crypto_bls_g1_double
    ENTER   480
    mv      s1, a1
    mv      s2, a0
    C3      crypto_bls_fp_mul_standard, s2, 0, s2, 0, sp, GD_A
    C3      crypto_bls_fp_mul_standard, s2, 48, s2, 48, sp, GD_B
    C3      crypto_bls_fp_mul_standard, sp, GD_B, sp, GD_B, sp, GD_C
    C3      crypto_bls_fp_add_standard, s2, 0, sp, GD_B, sp, GD_T
    C3      crypto_bls_fp_mul_standard, sp, GD_T, sp, GD_T, sp, GD_U
    C3      crypto_bls_fp_sub_standard, sp, GD_U, sp, GD_A, sp, GD_T
    C3      crypto_bls_fp_sub_standard, sp, GD_T, sp, GD_C, sp, GD_U
    C3      crypto_bls_fp_add_standard, sp, GD_U, sp, GD_U, sp, GD_D
    C3      crypto_bls_fp_add_standard, sp, GD_A, sp, GD_A, sp, GD_E
    C3      crypto_bls_fp_add_standard, sp, GD_E, sp, GD_A, sp, GD_U
    C3      crypto_bls_fp_mul_standard, sp, GD_U, sp, GD_U, sp, GD_F
    C3      crypto_bls_fp_add_standard, sp, GD_D, sp, GD_D, sp, GD_T
    C3      crypto_bls_fp_sub_standard, sp, GD_F, sp, GD_T, sp, GD_X
    C3      crypto_bls_fp_sub_standard, sp, GD_D, sp, GD_X, sp, GD_T
    C3      crypto_bls_fp_mul_standard, sp, GD_U, sp, GD_T, sp, GD_F
    C3      crypto_bls_fp_add_standard, sp, GD_C, sp, GD_C, sp, GD_T
    C3      crypto_bls_fp_add_standard, sp, GD_T, sp, GD_T, sp, GD_E
    C3      crypto_bls_fp_add_standard, sp, GD_E, sp, GD_E, sp, GD_T
    C3      crypto_bls_fp_sub_standard, sp, GD_F, sp, GD_T, sp, GD_Y
    C3      crypto_bls_fp_add_standard, s2, 48, s2, 48, sp, GD_T
    C3      crypto_bls_fp_mul_standard, sp, GD_T, s2, 96, sp, GD_Z
    IS_ZERO s2, 96, 48
    snez    t0, t0
    neg     t0, t0
    mv      t4, s2
    mv      t5, s1
    addi    t6, sp, GD_X
    li      t2, 18
1:  ld      t1, 0(t4)
    ld      t3, 0(t6)
    xor     t3, t3, t1
    and     t3, t3, t0
    xor     t1, t1, t3
    sd      t1, 0(t5)
    addi    t4, t4, 8
    addi    t5, t5, 8
    addi    t6, t6, 8
    addi    t2, t2, -1
    bnez    t2, 1b
    li      a0, CRYPTO_OK
    LEAVE   480
END_FUNCTION crypto_bls_g1_double

    .p2align 3
/* Temporary standard entry: (a, result) -> CRYPTO_OK; operands are disjoint. */
LOCAL_FUNCTION crypto_bls_fp_neg
    UNWIND_END_PROLOGUE
    mv      t6, a0
    mv      a0, a1
    mv      a1, t6
    ld      a3, 0(a1)
    ld      a4, 8(a1)
    ld      a5, 16(a1)
    ld      a6, 24(a1)
    ld      a7, 32(a1)
    ld      t0, 40(a1)
    or      t1, a3, a4
    or      t1, t1, a5
    or      t1, t1, a6
    or      t1, t1, a7
    or      t1, t1, t0
    snez    t1, t1                          # mask t1: all ones when a != 0
    neg     t1, t1
    lla     a1, 896f                        # (p - a) and mask
    li      t2, 0
    ld      t3, 0(a1)
    SUBBORROW t3, a3, t2, t4, t5
    and     t3, t3, t1
    sd      t3, 0(a0)
    ld      t3, 8(a1)
    SUBBORROW t3, a4, t2, t4, t5
    and     t3, t3, t1
    sd      t3, 8(a0)
    ld      t3, 16(a1)
    SUBBORROW t3, a5, t2, t4, t5
    and     t3, t3, t1
    sd      t3, 16(a0)
    ld      t3, 24(a1)
    SUBBORROW t3, a6, t2, t4, t5
    and     t3, t3, t1
    sd      t3, 24(a0)
    ld      t3, 32(a1)
    SUBBORROW t3, a7, t2, t4, t5
    and     t3, t3, t1
    sd      t3, 32(a0)
    ld      t3, 40(a1)
    SUBBORROW t3, t0, t2, t4, t5
    and     t3, t3, t1
    sd      t3, 40(a0)
    li      a0, CRYPTO_OK
    ret
END_FUNCTION crypto_bls_fp_neg
    .p2align 3
896:
    BLS_FP_MODULUS

/* Staged common ABI: crypto_bls_fp_canonical(a, result). */
LOCAL_FUNCTION crypto_bls_fp_canonical
    ENTER   48
    li      t0, 1
    sd      t0, 0(sp)
    sd      zero, 8(sp)
    sd      zero, 16(sp)
    sd      zero, 24(sp)
    sd      zero, 32(sp)
    sd      zero, 40(sp)
    mv      a2, a1
    mv      a1, sp
    call    crypto_bls_fp_mul_standard
    LEAVE   48
END_FUNCTION crypto_bls_fp_canonical

/* Input-first ABI; the result is disjoint from the encoded bytes. */
LOCAL_FUNCTION crypto_bls_fp_from_bytes
    ENTER   48
    mv      s1, a1
    LOAD_BE64 a2, a0, 40, t6
    LOAD_BE64 a3, a0, 32, t6
    LOAD_BE64 a4, a0, 24, t6
    LOAD_BE64 a5, a0, 16, t6
    LOAD_BE64 a6, a0, 8, t6
    LOAD_BE64 a7, a0, 0, t6
    lla     t4, 897f                        # below p?
    li      t0, 0
    ld      t1, 0(t4)
    BORROWOF a2, t1, t0, t2, t3
    ld      t1, 8(t4)
    BORROWOF a3, t1, t0, t2, t3
    ld      t1, 16(t4)
    BORROWOF a4, t1, t0, t2, t3
    ld      t1, 24(t4)
    BORROWOF a5, t1, t0, t2, t3
    ld      t1, 32(t4)
    BORROWOF a6, t1, t0, t2, t3
    ld      t1, 40(t4)
    BORROWOF a7, t1, t0, t2, t3
    beqz    t0, 9f
    sd      a2, 0(sp)
    sd      a3, 8(sp)
    sd      a4, 16(sp)
    sd      a5, 24(sp)
    sd      a6, 32(sp)
    sd      a7, 40(sp)
    mv      a0, sp                          # n * R^2 / R
    addi    a1, t4, BLS_FP_RECORD_R2
    mv      a2, s1
    call    crypto_bls_fp_mul_standard
    li      a0, CRYPTO_OK
    LEAVE   48
9:  li      a0, CRYPTO_INVALID_ENCODING
    LEAVE   48
END_FUNCTION crypto_bls_fp_from_bytes

    .p2align 3
897:
    BLS_FP_MODULUS
    .quad   0x89F3FFFCFFFCFFFD
    .quad   0x760900000002FFFD, 0xEBF4000BC40C0002, 0x5F48985753C758BA, 0x77CE585370525745, 0x5C071A97A256EC6D, 0x15F65EC3FA80E493
    .quad   0xF4DF1F341C341746, 0x0A76E6A609D104F1, 0x8DE5476C4C95B6D5, 0x67EB88A9939D83C0, 0x9A793E85B519952D, 0x11988FE592CAE3AA

/* Staged (base, exponent, result) entry; table slot zero is dead scratch after setup. */
    .p2align 3
.macro SET_ONE_POW_STANDARD rd, od
    lla     t4, 900b
    addi    t4, t4, BLS_FP_RECORD_ONE
    ADDR    t5, \rd, \od
    li      t2, 6
81: ld      t3, 0(t4)
    sd      t3, 0(t5)
    addi    t4, t4, 8
    addi    t5, t5, 8
    addi    t2, t2, -1
    bnez    t2, 81b
.endm
LOCAL_FUNCTION crypto_bls_fp_pow
    ENTER   FW_SIZE
    mv      s1, a2
    mv      s2, a1
    SET_ONE_POW_STANDARD sp, FW_TAB                      # the table: base^0 to base^15
    COPY    sp, FW_TAB + 48, a0, 0, 48
    addi    s4, sp, FW_TAB + 96
    li      s3, 2
0:  addi    a0, s4, -48
    addi    a1, sp, FW_TAB + 48
    mv      a2, s4
    call    crypto_bls_fp_mul_standard
    addi    s4, s4, 48
    addi    s3, s3, 1
    li      t0, 16
    bltu    s3, t0, 0b
    li      s3, 95                          # nibble index
1:  srli    t0, s3, 4                       # skip the zero nibbles above the top one
    slli    t0, t0, 3
    add     t0, s2, t0
    ld      t0, 0(t0)
    slli    t1, s3, 2
    srl     t0, t0, t1
    andi    s5, t0, 15
    bnez    s5, 2f
    addi    s3, s3, -1
    bgez    s3, 1b
    SET_ONE_POW_STANDARD sp, FW_ACC                      # e = 0: 1
    j       4f
2:  li      t0, 48                          # acc = base^n for the top nibble
    mul     t0, s5, t0
    add     s4, sp, t0
    addi    s4, s4, FW_TAB
    COPY    sp, FW_ACC, s4, 0, 48
    addi    s3, s3, -1
    bltz    s3, 4f
3:
    addi    a0, sp, FW_ACC
    mv      a1, a0
    addi    a2, sp, FW_TAB
    call    crypto_bls_fp_mul_standard
    addi    a0, sp, FW_TAB
    mv      a1, a0
    addi    a2, sp, FW_ACC
    call    crypto_bls_fp_mul_standard
    addi    a0, sp, FW_ACC
    mv      a1, a0
    addi    a2, sp, FW_TAB
    call    crypto_bls_fp_mul_standard
    addi    a0, sp, FW_TAB
    mv      a1, a0
    addi    a2, sp, FW_ACC
    call    crypto_bls_fp_mul_standard
    srli    t0, s3, 4
    slli    t0, t0, 3
    add     t0, s2, t0
    ld      t0, 0(t0)
    slli    t1, s3, 2
    srl     t0, t0, t1
    andi    s5, t0, 15
    beqz    s5, 31f
    li      t0, 48
    mul     t0, s5, t0
    add     a1, sp, t0
    addi    a1, a1, FW_TAB
    addi    a0, sp, FW_ACC
    addi    a2, sp, FW_TAB
    call    crypto_bls_fp_mul_standard
    COPY    sp, FW_ACC, sp, FW_TAB, 48
31: addi    s3, s3, -1
    bgez    s3, 3b
4:  COPY    s1, 0, sp, FW_ACC, 48
    li      a0, CRYPTO_OK
    LEAVE   FW_SIZE
END_FUNCTION crypto_bls_fp_pow

/* Canonical infinity for the fixed-round G1 scalar loop. */
    .p2align 3
.Lg1_mul_infinity:
    .quad 0x760900000002FFFD, 0xEBF4000BC40C0002, 0x5F48985753C758BA, 0x77CE585370525745, 0x5C071A97A256EC6D, 0x15F65EC3FA80E493
    .quad 0x760900000002FFFD, 0xEBF4000BC40C0002, 0x5F48985753C758BA, 0x77CE585370525745, 0x5C071A97A256EC6D, 0x15F65EC3FA80E493
    .zero 48

/* crypto_bls_fp2_neg(a, result): -a with disjoint buffers; returns CRYPTO_OK. */
LOCAL_FUNCTION crypto_bls_fp2_neg
    ENTER   0
    mv      s1, a0
    mv      s2, a1
    C2      crypto_bls_fp_neg, s1, 0, s2, 0
    C2      crypto_bls_fp_neg, s1, 48, s2, 48
    LEAVE   0
END_FUNCTION crypto_bls_fp2_neg

/* crypto_bls_fp6_neg(a, result): -a (Fp6.neg) with disjoint buffers. Returns CRYPTO_OK. */
LOCAL_FUNCTION crypto_bls_fp6_neg
    ENTER   0
    mv      s1, a0
    mv      s2, a1
    C2      crypto_bls_fp2_neg, s1, 0, s2, 0
    C2      crypto_bls_fp2_neg, s1, 96, s2, 96
    C2      crypto_bls_fp2_neg, s1, 192, s2, 192
    LEAVE   0
END_FUNCTION crypto_bls_fp6_neg
    .option push
    .option rvc
    nop
    .option pop

/*
 * crypto_kzg_batch_inverse(in, &n, out): out[i] = 1 / in[i], and 0 for 0
 * (Fr.batchInverse): the products of the nonzero values before each one, one
 * inversion, then the walk back. out is disjoint from both inputs.
 */
.set BI_P, 0
.set BI_S, 32
.set BI_SIZE, 64
LOCAL_FUNCTION crypto_kzg_batch_inverse
    ENTER   BI_SIZE
    mv      s1, a2
    mv      s2, a0
    ld      s3, 0(a1)
    lla     t4, 940b
    addi    t4, t4, KZG_FR_RECORD_ONE
    .irp i, 0, 8, 16, 24
    ld      t3, \i(t4)
    sd      t3, BI_P+\i(sp)
    .endr
    li      s4, 0
1:  bgeu    s4, s3, 3f                      # out[i] = pre, the product of the nonzero values before i
    slli    s5, s4, 5
    add     s6, s1, s5
    add     s5, s2, s5
    .irp i, 0, 8, 16, 24
    ld      t3, BI_P+\i(sp)
    sd      t3, 0+\i(s6)
    .endr
    ld      t0, 0(s5)
    ld      t1, 8(s5)
    or      t0, t0, t1
    ld      t1, 16(s5)
    or      t0, t0, t1
    ld      t1, 24(s5)
    or      t0, t0, t1
    beqz    t0, 2f
    RMUL    sp, BI_S, sp, BI_P, s5, 0
    .irp i, 0, 8, 16, 24
    ld      t3, BI_S+\i(sp)
    sd      t3, BI_P+\i(sp)
    .endr
2:  addi    s4, s4, 1
    j       1b
3:  C2      crypto_kzg_fr_inverse, sp, BI_P, sp, BI_S      # s = 1 / the product
4:  beqz    s4, 9f
    addi    s4, s4, -1
    slli    s5, s4, 5
    add     s6, s1, s5
    add     s5, s2, s5
    ld      t0, 0(s5)
    ld      t1, 8(s5)
    or      t0, t0, t1
    ld      t1, 16(s5)
    or      t0, t0, t1
    ld      t1, 24(s5)
    or      t0, t0, t1
    bnez    t0, 5f
    .irp i, 0, 8, 16, 24
    sd      zero, \i(s6)
    .endr
    j       4b
5:  RMUL    sp, BI_P, s6, 0, sp, BI_S      # out[i] = pre s; s = s in[i]
    .irp i, 0, 8, 16, 24
    ld      t3, BI_P+\i(sp)
    sd      t3, 0+\i(s6)
    .endr
    RMUL    sp, BI_P, sp, BI_S, s5, 0
    .irp i, 0, 8, 16, 24
    ld      t3, BI_P+\i(sp)
    sd      t3, BI_S+\i(sp)
    .endr
    j       4b
9:  li      a0, 0
    LEAVE   BI_SIZE
END_FUNCTION crypto_kzg_batch_inverse

FUNCTION crypto_kzg_recover_cells_and_kzg_proofs
    ENTER   16
    mv      s1, a0                          # settings
    mv      s2, a1                          # cell indices
    mv      s3, a2                          # cells
    mv      s4, a3                          # scratch, then work
    mv      s5, a4
    mv      s6, a5
    KZG_SCRATCH_CHECK s4, zero, 8f
    addi    s4, s4, 8
    ld      s7, CRYPTO_KZG_LIST_COUNT(s2)   # n
    ld      t0, CRYPTO_KZG_LIST_COUNT(s3)
    bne     t0, s7, 4f
    li      t0, CRYPTO_KZG_CELLS_PER_EXT_BLOB / 2
    bltu    s7, t0, 5f
    li      t0, CRYPTO_KZG_CELLS_PER_EXT_BLOB
    bgtu    s7, t0, 6f
    addi    a1, s2, CRYPTO_KZG_LIST_COUNT
    ld      t0, CRYPTO_KZG_LIST_OFFSET(s2)
    add     s2, s2, t0
    ld      t0, CRYPTO_KZG_LIST_OFFSET(s3)
    add     s3, s3, t0
    mv      a0, s2
    call    crypto_kzg_check_cell_indices
    bnez    a0, 9f
    li      t0, 1                           # strictly ascending
1:  bgeu    t0, s7, 2f
    slli    t1, t0, 3
    add     t1, s2, t1
    ld      t2, -8(t1)
    ld      t3, 0(t1)
    bleu    t3, t2, 7f
    addi    t0, t0, 1
    j       1b
2:  li      s8, 0                           # cellToCosetEvals
3:  bgeu    s8, s7, 10f
    slli    t1, s8, 11
    add     a2, s4, t1
    add     a0, s3, t1
    lla     a1, .Lkzg_order_64
    call    crypto_kzg_blob_to_poly
    bnez    a0, 9f
    addi    s8, s8, 1
    j       3b
10: li      t0, RC_ROU                      # the 8192-th roots of unity
    add     s9, s4, t0
    mv      a0, s9
    mv      a1, a0
    lla     a0, .Lkzg_order_8192
    call    crypto_kzg_roots_of_unity
    li      s10, RC_EXT                      # E: the values in their places, zeros elsewhere
    add     s10, s10, s4
    mv      a3, s10
    li      a5, 262144
    ZERO_BYTES a3, a5
    li      s8, 0
12: bgeu    s8, s7, 14f
    slli    t1, s8, 3
    add     t1, s2, t1
    ld      t1, 0(t1)
    slli    t1, t1, 11
    add     a3, s10, t1
    slli    t1, s8, 11
    add     a4, s4, t1
    li      a5, 2048
    COPY_BYTES a3, a4, a5
    addi    s8, s8, 1
    j       12b
14: mv      a0, s10
    lla     a1, 984f
    lla     a2, 985f
    call    crypto_kzg_bit_reversal
    li      a0, RC_R128                     # the missing cells, and their roots
    add     a0, a0, s4
    mv      a1, a0
    lla     a0, .Lkzg_order_128
    call    crypto_kzg_roots_of_unity
    li      s11, RC_MISS
    add     s11, s11, s4                     # the missing list; its count in s0
    li      a3, 0                           # cell index ci
    li      s0, 0
15: li      a4, 0
16: bgeu    a4, s7, 17f
    slli    t1, a4, 3
    add     t1, s2, t1
    ld      t1, 0(t1)
    beq     t1, a3, 18f
    addi    a4, a4, 1
    j       16b
17: slli    t1, s0, 3
    add     t1, s11, t1
    sd      a3, 0(t1)
    addi    s0, s0, 1
18: addi    a3, a3, 1
    li      t0, 128
    bltu    a3, t0, 15b
    li      t0, RC_SHORT                    # the short polynomial: 1, then times (X - x) for each
    add     s8, s4, t0
    SET_FR_ONE s8, 0, 940b
    li      a7, 0                           # missing cells done; also the length - 1
    sd      a7, 0(sp)
20: ld      a7, 0(sp)
    bgeu    a7, s0, 25f
    slli    t1, a7, 3                       # x = root rev(mci) of 128
    add     t1, s11, t1
    ld      a2, 0(t1)
    li      a3, 7
    REV_BITS a4, a2, a3
    slli    a4, a4, 5
    li      t0, RC_R128
    add     a4, a4, t0
    add     a4, s4, a4
    li      s3, RC_X                        # retain the root offset across field calls
    add     a3, s4, s3
    li      a5, 32
    COPY_BYTES a3, a4, a5
    ld      a7, 0(sp)                    # p[L] = p[L - 1], L = count + 1
    slli    t1, a7, 5
    add     a4, s8, t1
    addi    a3, a4, 32
    li      a5, 32
    COPY_BYTES a3, a4, a5
    ld      s9, 0(sp)                    # k from L - 1 down to 1: p[k] = p[k - 1] - x p[k]
21: beqz    s9, 22f
    li      t0, RC_T + 32
    add     a2, s4, t0
    slli    a0, s9, 5
    add     a0, s8, a0
    li      t0, RC_X
    add     a1, s4, t0
    call    crypto_kzg_fr_mul
    slli    a2, s9, 5
    add     a2, s8, a2
    addi    a0, a2, -32
    li      t0, RC_T + 32
    add     a1, s4, t0
    call    crypto_kzg_fr_sub
    addi    s9, s9, -1
    j       21b
22: mv      a0, s8                          # p[0] = -(x p[0])
    add     a1, s4, s3
    li      t0, RC_T + 32
    add     a2, s4, t0
    call    crypto_kzg_fr_mul
    li      t0, RC_T + 32
    add     a0, s4, t0
    mv      a1, s8
    call    crypto_kzg_fr_neg
    ld      a7, 0(sp)
    addi    a7, a7, 1
    sd      a7, 0(sp)
    j       20b
25: li      t0, RC_ZC                       # Z: coefficient i of the short one at 64 i
    add     s9, s4, t0
    mv      a3, s9
    li      a5, 262144
    ZERO_BYTES a3, a5
    li      a6, 0
27: bgtu    a6, s0, 28f
    slli    t1, a6, 5
    add     a4, s8, t1
    slli    t1, a6, 11
    add     a3, s9, t1
    li      a5, 32
    COPY_BYTES a3, a4, a5
    addi    a6, a6, 1
    j       27b
28: li      t0, RC_ZE                       # the FFT of Z
    add     s8, s4, t0
    mv      a3, s8
    mv      a4, s9
    li      a5, 262144
    COPY_BYTES a3, a4, a5
    mv      a0, s8
    lla     a1, 984f
    li      s3, RC_ROU                     # reuse the roots pointer for the remaining transforms
    add     s3, s3, s4
    mv      a2, s3
    lla     a3, 987b
    call    crypto_kzg_fft
    li      s11, 0                          # E Z, then P Z = its inverse FFT
29: slli    t1, s11, 5
    add     a0, s8, t1
    add     a1, s10, t1
    li      t0, RC_T + 32
    add     a2, s4, t0
    call    crypto_kzg_fr_mul
    slli    t1, s11, 5
    add     t1, s10, t1
    li      t2, RC_T + 32
    add     t2, s4, t2
    COPY    t1, 0, t2, 0, 32
    addi    s11, s11, 1
    li      t0, 8192
    bltu    s11, t0, 29b
    mv      a0, s10
    lla     a1, 984f
    mv      a2, s3
    lla     a3, 988b
    call    crypto_kzg_fft
    mv      a0, s10                         # P Z and Z over the coset
    lla     a1, 984f
    mv      a2, s3
    lla     a3, 987b
    call    crypto_kzg_coset_fft
    mv      a3, s8
    mv      a4, s9
    li      a5, 262144
    COPY_BYTES a3, a4, a5
    mv      a0, s8
    lla     a1, 984f
    mv      a2, s3
    lla     a3, 987b
    call    crypto_kzg_coset_fft
    li      t0, RC_ZI                       # P = P Z / Z over the coset
    add     s9, s4, t0
    mv      a2, s9
    mv      a0, s8
    lla     a1, .Lkzg_order_8192
    call    crypto_kzg_batch_inverse
    li      s11, 0
30: slli    t1, s11, 5
    add     a0, s10, t1
    add     a1, s9, t1
    li      t0, RC_T + 32
    add     a2, s4, t0
    call    crypto_kzg_fr_mul
    slli    t1, s11, 5
    add     t1, s10, t1
    li      t2, RC_T + 32
    add     t2, s4, t2
    COPY    t1, 0, t2, 0, 32
    addi    s11, s11, 1
    li      t0, 8192
    bltu    s11, t0, 30b
    mv      a0, s10
    lla     a1, 984f
    mv      a2, s3
    lla     a3, 988b
    call    crypto_kzg_coset_fft
    mv      a0, s1                          # the cells and proofs of the first 4096 coefficients
    mv      a1, s10
    mv      a2, s3
    mv      a3, s5
    mv      a4, s6
    call    crypto_kzg_fk20
    li      a0, CRYPTO_OK
9:  LEAVE   16
8:  li      a0, CRYPTO_BUFFER_TOO_SMALL
    LEAVE   16
4:  li      a0, CRYPTO_KZG_LENGTH_MISMATCH
    LEAVE   16
5:  li      a0, CRYPTO_KZG_NOT_ENOUGH_CELLS
    LEAVE   16
6:  li      a0, CRYPTO_KZG_TOO_MANY_CELLS
    j       9b
7:  li      a0, CRYPTO_KZG_INDICES_NOT_ASCENDING
    j       9b
END_FUNCTION crypto_kzg_recover_cells_and_kzg_proofs
    .space  20  # Keep the linked bit reversal and field routines in place.

/* In-place bit reversal. Arguments are array, &n, &size. */
LOCAL_FUNCTION crypto_kzg_bit_reversal
    UNWIND_END_PROLOGUE
    ld      a1, 0(a1)
    ld      a2, 0(a2)
    beqz    a2, 4f                          # zero-sized entries need no loads or stores
    LOG2    a1                              # t0 = log2 n
    mv      a3, t0
    li      a4, 0                           # i
1:  mv      a5, a4                          # j = rev(i)
    mv      a6, a3
    REV_BITS a7, a5, a6
    bgeu    a4, a7, 3f
    mul     a5, a4, a2                      # swap entries i and j
    add     a5, a0, a5
    mul     a6, a7, a2
    add     a6, a0, a6
    mv      t3, a2
2:  ld      t4, 0(a5)
    ld      t5, 0(a6)
    sd      t5, 0(a5)
    sd      t4, 0(a6)
    addi    a5, a5, 8
    addi    a6, a6, 8
    addi    t3, t3, -8
    bnez    t3, 2b
3:  addi    a4, a4, 1
    bltu    a4, a1, 1b
4:  li      a0, 0
    ret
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
    addi    sp, sp, -32
    UNWIND_ALLOC 32
    sd      ra, 0(sp)
    UNWIND_SAVE ra, 0
    sd      s1, 8(sp)
    UNWIND_SAVE s1, 8
    sd      s2, 16(sp)
    UNWIND_SAVE s2, 16
    sd      s3, 24(sp)
    UNWIND_SAVE s3, 24
    UNWIND_END_PROLOGUE
    mv      s1, a0
    mv      s2, a1
    mv      s3, a2
    call    crypto_bls_fp_add_standard
    C3      crypto_bls_fp_add_standard, s1, 48, s2, 48, s3, 48
    UNWIND_BEGIN_EPILOGUE
    ld      s3, 24(sp)
    UNWIND_RESTORE s3
    ld      s2, 16(sp)
    UNWIND_RESTORE s2
    ld      s1, 8(sp)
    UNWIND_RESTORE s1
    ld      ra, 0(sp)
    UNWIND_RESTORE ra
    addi    sp, sp, 32
    UNWIND_FREE 32
    UNWIND_END_EPILOGUE
    ret
END_FUNCTION crypto_bls_fp2_add
    /* Upper halfword for Sail's four-byte fetch at the compressed RET. */
    .2byte  0x0001

    .p2align 3
/* crypto_bls_fp2_sub(a, b, result): coefficientwise subtraction into disjoint output. */
LOCAL_FUNCTION crypto_bls_fp2_sub
    addi    sp, sp, -32
    UNWIND_ALLOC 32
    sd      ra, 0(sp)
    UNWIND_SAVE ra, 0
    sd      s1, 8(sp)
    UNWIND_SAVE s1, 8
    sd      s2, 16(sp)
    UNWIND_SAVE s2, 16
    sd      s3, 24(sp)
    UNWIND_SAVE s3, 24
    UNWIND_END_PROLOGUE
    mv      s1, a0
    mv      s2, a1
    mv      s3, a2
    call    crypto_bls_fp_sub_standard
    C3      crypto_bls_fp_sub_standard, s1, 48, s2, 48, s3, 48
    UNWIND_BEGIN_EPILOGUE
    ld      s3, 24(sp)
    UNWIND_RESTORE s3
    ld      s2, 16(sp)
    UNWIND_RESTORE s2
    ld      s1, 8(sp)
    UNWIND_RESTORE s1
    ld      ra, 0(sp)
    UNWIND_RESTORE ra
    addi    sp, sp, 32
    UNWIND_FREE 32
    UNWIND_END_EPILOGUE
    ret
END_FUNCTION crypto_bls_fp2_sub
    /* Upper halfword for Sail's four-byte fetch at the compressed RET. */
    .2byte  0x0001

    .p2align 3
/* crypto_bls_fp2_mul_nr(a, result): multiply by 1 + u into disjoint output. */
LOCAL_FUNCTION crypto_bls_fp2_mul_nr
    addi    sp, sp, -32
    UNWIND_ALLOC 32
    sd      ra, 0(sp)
    UNWIND_SAVE ra, 0
    sd      s1, 8(sp)
    UNWIND_SAVE s1, 8
    sd      s2, 16(sp)
    UNWIND_SAVE s2, 16
    sd      s3, 24(sp)
    UNWIND_SAVE s3, 24
    UNWIND_END_PROLOGUE
    mv      s1, a0
    mv      s3, a1
    addi    s2, a0, 48
    mv      a1, s2
    mv      a2, s3
    call    crypto_bls_fp_sub_standard
    C3      crypto_bls_fp_add_standard, s1, 0, s2, 0, s3, 48
    UNWIND_BEGIN_EPILOGUE
    ld      s3, 24(sp)
    UNWIND_RESTORE s3
    ld      s2, 16(sp)
    UNWIND_RESTORE s2
    ld      s1, 8(sp)
    UNWIND_RESTORE s1
    ld      ra, 0(sp)
    UNWIND_RESTORE ra
    addi    sp, sp, 32
    UNWIND_FREE 32
    UNWIND_END_EPILOGUE
    ret
END_FUNCTION crypto_bls_fp2_mul_nr
    /* Upper halfword for Sail's four-byte fetch at the compressed RET. */
    .2byte  0x0001

    .p2align 3
/* crypto_bls_fp2_mul_fp(a, k, result): multiply by the embedded scalar into disjoint output. */
LOCAL_FUNCTION crypto_bls_fp2_mul_fp
    addi    sp, sp, -32
    UNWIND_ALLOC 32
    sd      ra, 0(sp)
    UNWIND_SAVE ra, 0
    sd      s1, 8(sp)
    UNWIND_SAVE s1, 8
    sd      s2, 16(sp)
    UNWIND_SAVE s2, 16
    sd      s3, 24(sp)
    UNWIND_SAVE s3, 24
    UNWIND_END_PROLOGUE
    mv      s1, a0
    mv      s2, a1
    mv      s3, a2
    call    crypto_bls_fp_mul_standard
    C3      crypto_bls_fp_mul_standard, s1, 48, s2, 0, s3, 48
    UNWIND_BEGIN_EPILOGUE
    ld      s3, 24(sp)
    UNWIND_RESTORE s3
    ld      s2, 16(sp)
    UNWIND_RESTORE s2
    ld      s1, 8(sp)
    UNWIND_RESTORE s1
    ld      ra, 0(sp)
    UNWIND_RESTORE ra
    addi    sp, sp, 32
    UNWIND_FREE 32
    UNWIND_END_EPILOGUE
    ret
END_FUNCTION crypto_bls_fp2_mul_fp
    /* Upper halfword for Sail's four-byte fetch at the compressed RET. */
    .2byte  0x0001

    .p2align 3
/* crypto_bls_fp6_add(a, b, result): add three Fp2 coefficients into disjoint output. */
LOCAL_FUNCTION crypto_bls_fp6_add
    addi    sp, sp, -32
    UNWIND_ALLOC 32
    sd      ra, 0(sp)
    UNWIND_SAVE ra, 0
    sd      s1, 8(sp)
    UNWIND_SAVE s1, 8
    sd      s2, 16(sp)
    UNWIND_SAVE s2, 16
    sd      s3, 24(sp)
    UNWIND_SAVE s3, 24
    UNWIND_END_PROLOGUE
    mv      s1, a0
    mv      s2, a1
    mv      s3, a2
    call    crypto_bls_fp2_add
    C3      crypto_bls_fp2_add, s1, 96, s2, 96, s3, 96
    C3      crypto_bls_fp2_add, s1, 192, s2, 192, s3, 192
    UNWIND_BEGIN_EPILOGUE
    ld      s3, 24(sp)
    UNWIND_RESTORE s3
    ld      s2, 16(sp)
    UNWIND_RESTORE s2
    ld      s1, 8(sp)
    UNWIND_RESTORE s1
    ld      ra, 0(sp)
    UNWIND_RESTORE ra
    addi    sp, sp, 32
    UNWIND_FREE 32
    UNWIND_END_EPILOGUE
    ret
END_FUNCTION crypto_bls_fp6_add
    /* Upper halfword for Sail’s four-byte fetch at the compressed RET. */
    .2byte  0x0001
