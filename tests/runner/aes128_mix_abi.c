/* Direct test of the production AES mix through the existing ABI probe. */
#include <inttypes.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

typedef struct {
    uint64_t fn, arg[5], paint, status, fault, stack, scratch[4], more[2];
} abi_ctx;

extern void abi_call(abi_ctx *ctx);
extern uint64_t crypto_aes128_ctr(const void *key, const void *counter, const void *source, void *output);

static int run_vectors(const char *path, uint64_t stack_bound, size_t expected_count) {
    FILE *stream = fopen(path, "rb");
    if (stream == NULL)
        return 1;
    struct { uint64_t selector; uint8_t input[64], key[64], expected[64]; } sample;
    size_t count = 0;
    size_t bytes;
    while ((bytes = fread(&sample, 1, sizeof(sample), stream)) == sizeof(sample)) {
        _Alignas(16) uint64_t buffer[10] = {[0] = UINT64_C(0x690b5ceb42b465d1),
                                            [9] = UINT64_C(0x7004d3b2689149c2)};
        _Alignas(16) uint64_t key[10] = {[0] = UINT64_C(0x1122334455667788),
                                         [9] = UINT64_C(0xaabbccddeeff0011)};
        _Alignas(16) uint64_t selector[3] = {UINT64_C(0x1234000000000000), sample.selector,
                                             UINT64_C(0x0000000000004321)};
        memcpy(key + 1, sample.key, sizeof(sample.key));
        memcpy(buffer + 1, sample.input, sizeof(sample.input));
        abi_ctx call = {.fn = (uintptr_t)crypto_aes128_ctr + AES_MIX_OFFSET, .arg = {(uintptr_t)(buffer + 1), (uintptr_t)(key + 1), (uintptr_t)(selector + 1)},
                        .paint = 512, .status = UINT64_MAX, .fault = UINT64_MAX};
        abi_call(&call);
        if (call.fault || call.status || call.stack > stack_bound ||
            buffer[0] != UINT64_C(0x690b5ceb42b465d1) ||
            buffer[9] != UINT64_C(0x7004d3b2689149c2) ||
            key[0] != UINT64_C(0x1122334455667788) ||
            key[9] != UINT64_C(0xaabbccddeeff0011) ||
            memcmp(key + 1, sample.key, sizeof(sample.key)) ||
            selector[0] != UINT64_C(0x1234000000000000) ||
            selector[1] != sample.selector ||
            selector[2] != UINT64_C(0x0000000000004321) || memcmp(buffer + 1, sample.expected, sizeof(sample.expected))) {
            fprintf(stderr, "%s case %zu failed (ABI=%" PRIu64 ", status=%" PRIu64 ", stack=%" PRIu64 ")\n",
                    path, count, call.fault, call.status, call.stack);
            fclose(stream);
            return 1;
        }
        ++count;
    }
    int failed = ferror(stream) || bytes != 0 || count != expected_count;
    if (fclose(stream) != 0 || failed)
        return 1;
    printf("%s passed %zu cases in all 64 lanes\n", path, count);
    return 0;
}

int main(int argc, char **argv) {
    if (argc != 4)
        return 2;
    uint64_t stack_bound = strtoull(argv[1], NULL, 10);
    return run_vectors(argv[2], stack_bound, 3) || run_vectors(argv[3], stack_bound, 5120);
}
