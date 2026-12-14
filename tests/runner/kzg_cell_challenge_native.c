#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

enum { WORK = 112 + 48 + 2112, SLACK = 32, OLD = 0xa5 };

extern uint64_t test_kzg_cell_challenge(const void *request, void *scratch, void *result);

typedef struct {
    uint64_t fn, arg[5], paint, status, fault, stack, scratch[4], more[2];
} abi_ctx;

extern void abi_call(abi_ctx *ctx);

static _Alignas(8) unsigned char work[WORK + SLACK], result[32 + SLACK];

static void check(int condition, const char *message) {
    if (!condition) {
        fprintf(stderr, "%s\n", message);
        exit(1);
    }
}

static int untouched(const unsigned char *bytes, size_t size) {
    for (size_t i = 0; i < size; i++)
        if (bytes[i] != OLD)
            return 0;
    return 1;
}

static uint64_t direct_call(const void *request, unsigned rounding, uint64_t *peak) {
    abi_ctx ctx = {
        .fn = (uintptr_t)test_kzg_cell_challenge,
        .arg = {(uintptr_t)request, (uintptr_t)work, (uintptr_t)result},
        .paint = 8192,
    };
#if defined(__aarch64__)
    uint64_t saved_fpcr, observed_fpcr;
    __asm__ volatile("mrs %0, fpcr" : "=r"(saved_fpcr));
    const uint64_t fpcr = (saved_fpcr & ~(UINT64_C(3) << 22)) | ((uint64_t)rounding << 22);
    __asm__ volatile("msr fpcr, %0" :: "r"(fpcr) : "memory");
#endif
    abi_call(&ctx);
#if defined(__aarch64__)
    __asm__ volatile("mrs %0, fpcr" : "=r"(observed_fpcr));
    __asm__ volatile("msr fpcr, %0" :: "r"(saved_fpcr) : "memory");
    check(observed_fpcr == fpcr, "modified FPCR");
#else
    (void)rounding;
#endif
    check(ctx.fault == 0, "modified callee-saved state");
    check(ctx.stack <= 4096, "stack cap exceeded");
    if (ctx.stack > *peak)
        *peak = ctx.stack;
    return ctx.status;
}

int main(void) {
    /* Same two EthLib cases as KzgCellChallengeVectors.lean. */
    static const unsigned char expected[2][32] = {
        { 0x1a, 0x7b, 0x7f, 0xe8, 0xb3, 0x0a, 0x9d, 0x82,
          0x89, 0x58, 0xe8, 0x1e, 0xb3, 0x2e, 0xb2, 0xe1,
          0x3c, 0x0e, 0x81, 0xdf, 0x24, 0xef, 0x36, 0x94,
          0xdc, 0x82, 0x01, 0x7c, 0x4c, 0x2b, 0xb2, 0x0a },
        { 0x97, 0x7c, 0x63, 0x97, 0xf9, 0x64, 0x86, 0x08,
          0x83, 0xfd, 0x07, 0xe1, 0x34, 0x59, 0xd9, 0xb0,
          0x71, 0xe5, 0xe8, 0xc5, 0x6b, 0x44, 0x72, 0xb8,
          0x0a, 0x0e, 0x6b, 0xdd, 0x21, 0x34, 0x26, 0x1f },
    };
    static const _Alignas(8) unsigned char infinity[48] = {0xc0}, cell[2048] = {0};
    static const uint64_t commitment_index = 0, cell_index = 7;
    const uintptr_t pointer = (uintptr_t)infinity;
    uint64_t peak = 0;
    for (uint64_t n = 0; n <= 1; n++) {
        const uint64_t request[] = {n, (uintptr_t)&pointer, n, (uintptr_t)&commitment_index,
                                    (uintptr_t)&cell_index, (uintptr_t)cell, (uintptr_t)infinity};
        const uint64_t need = 112 + 2160*n;
        const uint64_t sizes[] = {8, need - 8, need, need + SLACK};
        for (unsigned i = 0; i < 4; i++) {
            memset(work, OLD, sizeof work);
            memset(result, OLD, sizeof result);
            memcpy(work, &sizes[i], sizeof(uint64_t));
            const uint64_t status = direct_call(request, i, &peak);
            check(memcmp(work, &sizes[i], 8) == 0, "scratch header changed");
            check(untouched(work + sizes[i], sizeof work - sizes[i]), "scratch overrun");
            if (sizes[i] < need) {
                check(status == 1, "expected BUFFER_TOO_SMALL");
                check(untouched(result, sizeof result), "wrote failed result");
                check(untouched(work + 8, sizeof work - 8), "short capacity wrote transcript");
            } else {
                check(status == 0, "valid challenge failed");
                check(memcmp(result, expected[n], 32) == 0, "wrong cell challenge");
                check(untouched(result + 32, SLACK), "result overrun");
                check(untouched(work + need, sizeof work - need), "used excess capacity");
            }
        }
    }
    printf("PASS 2 direct cell challenge vectors with four capacities each, stack peak %llu\n",
           (unsigned long long)peak);
    return 0;
}
