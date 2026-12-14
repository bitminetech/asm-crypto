#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

enum { BLOB = 131072, WORK = 131240, SLACK = 32, OLD = 0xa5 };

extern uint64_t test_kzg_challenge(
    const void *blob, const void *commitment, void *work, void *result);

typedef struct {
    uint64_t fn, arg[5], paint, status, fault, stack, scratch[4], more[2];
} abi_ctx;

extern void abi_call(abi_ctx *ctx);

static _Alignas(8) unsigned char blob[BLOB], commitment[48], saved[BLOB];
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

static uint64_t little_u64(const unsigned char *p) {
    uint64_t value = 0;
    for (unsigned i = 0; i < 8; i++)
        value |= (uint64_t)p[i] << (i * 8);
    return value;
}

static uint64_t direct_call(const void *commit, unsigned rounding, uint64_t *peak) {
    abi_ctx ctx = {
        .fn = (uintptr_t)test_kzg_challenge,
        .arg = {(uintptr_t)blob, (uintptr_t)commit, (uintptr_t)work, (uintptr_t)result},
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
    static const unsigned char prefix[32] = {
        'F', 'S', 'B', 'L', 'O', 'B', 'V', 'E', 'R', 'I', 'F', 'Y', '_', 'V', '1', '_',
        [30] = 16
    };
    static const uint64_t capacities[] = {8, WORK - 1, WORK, WORK + SLACK};
    int overlap, count = 0;
    uint64_t peak = 0;
    while ((overlap = getchar()) != EOF) {
        unsigned char digest[32], expected[32];
        check(overlap == 0 || overlap == 1, "vector overlap field");
        check(fread(blob, 1, sizeof(blob), stdin) == sizeof(blob), "vector blob");
        check(fread(commitment, 1, sizeof(commitment), stdin) == sizeof(commitment), "vector commitment");
        check(fread(digest, 1, sizeof(digest), stdin) == sizeof(digest), "vector digest");
        check(fread(expected, 1, sizeof(expected), stdin) == sizeof(expected), "vector scalar");
        memcpy(saved, blob, sizeof(blob));
        for (size_t n = 0; n < sizeof(capacities) / sizeof(*capacities); n++) {
            const uint64_t capacity = capacities[n];
            memset(work, OLD, sizeof(work));
            memset(result, OLD, sizeof(result));
            for (unsigned i = 0; i < 8; i++)
                work[i] = (unsigned char)(capacity >> (i * 8));
            check(direct_call(overlap ? blob + 8 : commitment, (unsigned)n, &peak) ==
                  (uint64_t)(capacity < WORK), "incorrect status");
            check(little_u64(work) == capacity, "modified capacity");
            check(!memcmp(blob, saved, sizeof(blob)), "modified blob");
            if (capacity < WORK) {
                check(untouched(work + 8, sizeof(work) - 8), "short workspace write");
                check(untouched(result, sizeof(result)), "short result write");
                continue;
            }
            check(!memcmp(result, expected, 32), "incorrect Montgomery value");
            check(untouched(result + 32, SLACK), "result suffix write");
            check(little_u64(work + 8) == 131200 && little_u64(work + 16) == 24 &&
                  little_u64(work + 24) == 131152, "incorrect ByteList header");
            check(!memcmp(work + 32, prefix, sizeof(prefix)), "incorrect prefix");
            check(!memcmp(work + 64, saved, BLOB), "incorrect copied blob");
            check(!memcmp(work + 64 + BLOB, commitment, 48), "incorrect copied commitment");
            check(untouched(work + 131184, 24), "ByteList padding write");
            check(!memcmp(work + 131208, digest, 32), "incorrect digest");
            check(untouched(work + WORK, SLACK), "workspace suffix write");
        }
        count++;
    }
    check(!ferror(stdin) && count == 4, "missing vectors");
    printf("PASS %d direct challenge vectors with four capacities each, stack peak %llu\n", count,
           (unsigned long long)peak);
    return 0;
}
