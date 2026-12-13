typedef unsigned long long u64;
extern u64 crypto_chacha20_aead_decrypt(const unsigned char *, const unsigned char *,
    const unsigned char *, const unsigned char *, unsigned char *);
typedef struct {
    u64 fn, arg[5], paint, status, fault, stack, scratch[4], more[2];
} abi_record;
extern void abi_call(abi_record *);

#include "chacha20_aead_decrypt_cases.h"

static const u64 guard = 0xcfd537ee49831123ULL;
static _Alignas(8) unsigned char sealed[MAX_TEXT + 64], aad[MAX_AAD + 64], plaintext[MAX_TEXT + 96];

static void word(unsigned char *out, u64 value) {
    for (unsigned i = 0; i < 8; ++i)
        out[i] = (unsigned char)(value >> (8 * i));
}

static void prepare(unsigned char *out, const unsigned char *in, unsigned length) {
    for (unsigned i = 0; i < length; ++i)
        out[i] = in[i];
}

static int unchanged(const unsigned char *input, const unsigned char *expected,
                     unsigned length, unsigned storage, unsigned char fill) {
    for (unsigned i = 0; i < storage; ++i)
        if (input[i] != (i >= 8 && i - 8 < length ? expected[i - 8] : fill))
            return 0;
    return 1;
}

static void header(unsigned char *buffer, unsigned offset, unsigned size) {
    word(buffer, offset + size + 7);
    word(buffer + 8, offset);
    word(buffer + 16, size);
}

static int guarded_list(const unsigned char *data, unsigned used, unsigned offset,
                        const unsigned char *payload, unsigned count, unsigned char fill) {
    unsigned char want[24];
    header(want, offset, count);
    for (unsigned i = 0; i < used; ++i) {
        unsigned char expected = fill;
        if (i >= 8 && i < 32)
            expected = want[i - 8];
        if (i >= 8 + offset && i - 8 - offset < count)
            expected = payload[i - 8 - offset];
        if (data[i] != expected)
            return 0;
    }
    return 1;
}

static int run(void) {
    for (unsigned row = 0; row < sizeof(cases) / sizeof(cases[0]); ++row) {
        const struct test_case *vector = &cases[row];
        unsigned plain_size = vector->sealed_size < 16 ? 0 : vector->sealed_size - 16;
        unsigned needed = 24 + plain_size;
        unsigned capacities[] = {8, 23, needed - 1, needed, needed + 37};
        for (unsigned pattern = 0; pattern < 2; ++pattern) {
            unsigned char fill = pattern ? 0xe9 : 0x2c;
            _Alignas(8) unsigned char key[48], nonce[28];
            unsigned sealed_offset = pattern ? 41 : 24, aad_offset = pattern ? 25 : 40;
            unsigned sealed_storage = sealed_offset + vector->sealed_size + 23;
            unsigned aad_storage = aad_offset + vector->aad_size + 23;
            for (unsigned i = 0; i < sizeof(key); ++i)
                key[i] = fill;
            for (unsigned i = 0; i < sizeof(nonce); ++i)
                nonce[i] = fill;
            for (unsigned i = 0; i < sealed_storage; ++i)
                sealed[i] = fill;
            for (unsigned i = 0; i < aad_storage; ++i)
                aad[i] = fill;
            prepare(key + 8, vector->key, 32);
            prepare(nonce + 8, vector->nonce, 12);
            header(sealed + 8, sealed_offset, vector->sealed_size);
            header(aad + 8, aad_offset, vector->aad_size);
            prepare(sealed + 8 + sealed_offset, vector->sealed, vector->sealed_size);
            prepare(aad + 8 + aad_offset, vector->aad, vector->aad_size);

            for (unsigned trial = 0; trial < sizeof(capacities) / sizeof(capacities[0]); ++trial) {
                unsigned capacity = capacities[trial], storage = capacity + 16;
                for (unsigned i = 0; i < storage; ++i)
                    plaintext[i] = fill;
                word(plaintext + 8, capacity);
                abi_record call;
                call.more[0] = 0;
                call.more[1] = 0;
                call.fn = (u64)crypto_chacha20_aead_decrypt;
                call.arg[0] = (u64)(key + 8);
                call.arg[1] = (u64)(nonce + 8);
                call.arg[2] = (u64)(sealed + 8);
                call.arg[3] = (u64)(aad + 8);
                call.arg[4] = (u64)(plaintext + 8);
                call.paint = 4096;
#if defined(__aarch64__)
                u64 saved_x18, saved_fpcr, actual_x18, actual_fpcr;
                u64 test_fpcr = (1ULL + pattern) << 22;
                __asm__ volatile("mov %0, x18\n\tmrs %1, fpcr\n\tmov x18, %2\n\tmsr fpcr, %3"
                    : "=&r"(saved_x18), "=&r"(saved_fpcr) : "r"(guard), "r"(test_fpcr) : "x18", "memory");
#endif
                abi_call(&call);
#if defined(__aarch64__)
                __asm__ volatile("mov %0, x18\n\tmrs %1, fpcr\n\tmov x18, %2\n\tmsr fpcr, %3"
                    : "=&r"(actual_x18), "=&r"(actual_fpcr) : "r"(saved_x18), "r"(saved_fpcr) : "x18", "memory");
                if (actual_x18 != guard || actual_fpcr != test_fpcr)
                    return 5;
#endif
                unsigned expected_status = vector->sealed_size < 16 ? 6 : capacity < needed ? 1 : vector->status;
                if (call.fault || call.stack > STACK_BYTES || call.status != expected_status)
                    return 1;
                if (expected_status == 0 && vector->plaintext_size != plain_size)
                    return 4;
                unsigned char out_header[24];
                word(out_header, capacity);
                word(out_header + 8, 24);
                word(out_header + 16, plain_size);
                for (unsigned i = 0; i < storage; ++i) {
                    unsigned char expected = fill;
                    if (i >= 8 && i < 16)
                        expected = out_header[i - 8];
                    if (expected_status == 0 && i >= 16 && i < 32)
                        expected = out_header[i - 8];
                    if (expected_status == 0 && i >= 32 && i < needed + 8)
                        expected = vector->plaintext[i - 32];
                    if (plaintext[i] != expected)
                        return 2;
                }
                if (!unchanged(key, vector->key, 32, sizeof(key), fill) ||
                    !unchanged(nonce, vector->nonce, 12, sizeof(nonce), fill) ||
                    !guarded_list(sealed, sealed_storage, sealed_offset, vector->sealed, vector->sealed_size, fill) ||
                    !guarded_list(aad, aad_storage, aad_offset, vector->aad, vector->aad_size, fill))
                    return 3;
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
