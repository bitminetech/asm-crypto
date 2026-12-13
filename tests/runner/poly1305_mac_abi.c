typedef unsigned long long u64;
extern u64 crypto_poly1305_mac(const unsigned char *, const unsigned char *, unsigned char *);
typedef struct {
    u64 fn, arg[5], paint, status, fault, stack, scratch[4], more[2];
} abi_record;
extern void abi_call(abi_record *);

#include "poly1305_mac_cases.h"
static const u64 guard = 0xd9fb83aebbe2237cULL;

static int run(void) {
    for (unsigned row = 0; row < sizeof(cases) / sizeof(cases[0]); ++row) {
        for (unsigned pattern = 0; pattern < 2; ++pattern) {
            _Alignas(8) unsigned char key[48], message[MAX_MESSAGE + 96], tag[32];
            const u64 count = cases[row].count, offset = pattern ? 56 : 24;
            const u64 size = offset + count + 3;
            const u64 header[3] = {size, offset, count};
            unsigned char fill = pattern ? 0xc4 : 0x3b;
            for (unsigned i = 0; i < sizeof(key); ++i)
                key[i] = i >= 8 && i < 40 ? cases[row].key[i - 8] : fill;
            for (unsigned i = 0; i < sizeof(message); ++i) {
                u64 j = i - 8ULL;
                if (j < 24)
                    message[i] = (unsigned char)(header[j / 8] >> (8 * (j % 8)));
                else if (j >= offset && j - offset < count)
                    message[i] = cases[row].data[j - offset];
                else
                    message[i] = fill;
            }
            for (unsigned i = 0; i < sizeof(tag); ++i)
                tag[i] = fill;
            abi_record call;
            call.fn = (u64)crypto_poly1305_mac;
            call.arg[0] = (u64)(key + 8);
            call.arg[1] = (u64)(message + 8);
            call.arg[2] = (u64)(tag + 8);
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
            if (call.status || call.fault || call.stack > STACK_BYTES)
                return 1;
            for (unsigned i = 0; i < sizeof(tag); ++i)
                if (tag[i] != (i >= 8 && i < 24 ? cases[row].expected[i - 8] : fill))
                    return 2;
            for (unsigned i = 0; i < sizeof(key); ++i)
                if (key[i] != (i >= 8 && i < 40 ? cases[row].key[i - 8] : fill))
                    return 3;
            for (unsigned i = 0; i < sizeof(message); ++i) {
                u64 j = i - 8ULL;
                unsigned char original = fill;
                if (j < 24)
                    original = (unsigned char)(header[j / 8] >> (8 * (j % 8)));
                else if (j >= offset && j - offset < count)
                    original = cases[row].data[j - offset];
                if (message[i] != original)
                    return 4;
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
