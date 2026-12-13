typedef unsigned long long u64;
extern u64 crypto_poly1305_init(const u64 *, u64 *);
typedef struct {
    u64 fn, arg[5], paint, status, fault, stack, scratch[4], more[2];
} abi_record;
extern void abi_call(abi_record *);

#include "poly1305_init_cases.h"
static const u64 guard = 0xd9fb83aebbe2237cULL;

static int run(void) {
    for (unsigned row = 0; row < sizeof(cases) / sizeof(cases[0]); ++row) {
        for (unsigned pattern = 0; pattern < 2; ++pattern) {
            u64 key[6], output[10];
            key[0] = key[5] = output[0] = output[9] = guard;
            for (unsigned i = 0; i < 4; ++i)
                key[1 + i] = cases[row].key[i];
            for (unsigned i = 0; i < 8; ++i)
                output[1 + i] = pattern ? ~cases[row].want[i] : guard;
            abi_record call;
            call.fn = (u64)crypto_poly1305_init;
            call.arg[0] = (u64)(key + 1);
            call.arg[1] = (u64)(output + 1);
            call.arg[2] = call.arg[3] = call.arg[4] = guard;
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
            if (call.status || call.fault || call.stack != STACK_BYTES)
                return 1;
            for (unsigned i = 0; i < 4; ++i)
                if (key[1 + i] != cases[row].key[i])
                    return 2;
            for (unsigned i = 0; i < 8; ++i)
                if (output[1 + i] != cases[row].want[i])
                    return 3;
            if (key[0] != guard || key[5] != guard || output[0] != guard || output[9] != guard)
                return 4;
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
