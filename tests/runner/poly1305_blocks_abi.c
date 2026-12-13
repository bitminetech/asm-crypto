typedef unsigned long long u64;
extern u64 crypto_poly1305_blocks(u64 *, const unsigned char *, const u64 *);
typedef struct {
    u64 fn, arg[5], paint, status, fault, stack, scratch[4], more[2];
} abi_record;
extern void abi_call(abi_record *);

#include "poly1305_blocks_cases.h"
static const u64 guard = 0xd9fb83aebbe2237cULL;

static int matches(const u64 state[8], const u64 residue[3]) {
    u64 lo = state[0] + 5;
    u64 mid = state[1] + (lo < state[0]);
    u64 hi = state[2] + (mid < state[1]);
    if (hi >= 4)
        return lo == residue[0] && mid == residue[1] && hi - 4 == residue[2];
    return state[0] == residue[0] && state[1] == residue[1] && state[2] == residue[2];
}

static int run(void) {
    for (unsigned row = 0; row < sizeof(cases) / sizeof(cases[0]); ++row) {
        for (unsigned pattern = 0; pattern < 2; ++pattern) {
            u64 state[10], control[4];
            _Alignas(8) unsigned char data[MAX_MESSAGE + 16];
            state[0] = state[9] = control[0] = control[3] = guard;
            control[1] = cases[row].count;
            control[2] = cases[row].pad;
            for (unsigned i = 0; i < 8; ++i)
                state[1 + i] = cases[row].state[i];
            for (unsigned i = 0; i < sizeof(data); ++i)
                data[i] = i >= 8 && i - 8 < control[1] ? cases[row].data[i - 8] : (pattern ? 0xc4 : 0x3b);
            abi_record call;
            call.fn = (u64)crypto_poly1305_blocks;
            call.arg[0] = (u64)(state + 1);
            call.arg[1] = (u64)(data + 8);
            call.arg[2] = (u64)(control + 1);
            call.arg[3] = call.arg[4] = guard;
            call.more[0] = call.more[1] = guard;
            call.paint = 4096;
#if defined(__aarch64__)
            u64 original_x18, original_fpcr, observed_x18, observed_fpcr;
            u64 test_fpcr = pattern ? (1ULL << 22) : (2ULL << 22);
            __asm__ volatile("mov %0, x18\n\tmrs %1, fpcr\n\tmov x18, %2\n\tmsr fpcr, %3"
                             : "=&r"(original_x18), "=&r"(original_fpcr)
                             : "r"(guard), "r"(test_fpcr) : "x18", "memory");
#endif
            abi_call(&call);
#if defined(__aarch64__)
            __asm__ volatile("mov %0, x18\n\tmrs %1, fpcr\n\tmov x18, %2\n\tmsr fpcr, %3"
                             : "=&r"(observed_x18), "=&r"(observed_fpcr)
                             : "r"(original_x18), "r"(original_fpcr) : "x18", "memory");
            if (observed_x18 != guard || observed_fpcr != test_fpcr)
                return 5;
#endif
            if (call.status || call.fault || call.stack > STACK_BYTES || (control[1] % 16 && call.stack != STACK_BYTES))
                return 1;
            if (state[3] > 4 || (state[3] == 4 && state[2] != 0) || !matches(state + 1, cases[row].want))
                return 2;
            for (unsigned i = cases[row].count ? 3 : 0; i < 8; ++i)
                if (state[1 + i] != cases[row].state[i])
                    return 3;
            if (state[0] != guard || state[9] != guard || control[0] != guard || control[3] != guard ||
                control[1] != cases[row].count || control[2] != cases[row].pad)
                return 4;
            for (unsigned i = 0; i < sizeof(data); ++i) {
                unsigned char original = i >= 8 && i - 8 < control[1] ? cases[row].data[i - 8] : (pattern ? 0xc4 : 0x3b);
                if (data[i] != original)
                    return 6;
            }
        }
    }
    return 0;
}

#if defined(__x86_64__)
__attribute__((force_align_arg_pointer))
#endif
void _start(void) {
    long status = run();
#if defined(__x86_64__)
    __asm__ volatile("syscall" : : "a"(60L), "D"(status) : "rcx", "r11", "memory");
#elif defined(__aarch64__)
    register long x0 __asm__("x0") = status;
    register long x8 __asm__("x8") = 93;
    __asm__ volatile("svc 0" : : "r"(x0), "r"(x8) : "memory");
#elif defined(__riscv)
    register long a0 __asm__("a0") = status;
    register long a7 __asm__("a7") = 93;
    __asm__ volatile("ecall" : : "r"(a0), "r"(a7) : "memory");
#endif
    __builtin_unreachable();
}
