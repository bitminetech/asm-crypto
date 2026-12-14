/* Exercise the linked AES-128 key expansion through the core ABI probe. */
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

static int check_planes(const uint64_t planes[88], const uint8_t expected[176]) {
    for (size_t round = 0; round < 11; ++round) {
        for (size_t lane = 0; lane < 64; ++lane) {
            unsigned byte = 0;
            for (size_t bit = 0; bit < 8; ++bit)
                byte |= ((planes[8 * round + bit] >> lane) & 1) << bit;
            if (byte != expected[16 * round + lane % 16])
                return 1;
        }
    }
    return 0;
}

static int run_vectors(const char *path, uint64_t stack_bound, size_t expected_count) {
    FILE *stream = fopen(path, "rb");
    if (stream == NULL)
        return 1;
    const uint64_t left = UINT64_C(0x690b5ceb42b465d1);
    const uint64_t right = UINT64_C(0x7004d3b2689149c2);
    uint8_t expected[176];
    size_t count = 0;
    size_t bytes;
    while ((bytes = fread(expected, 1, sizeof(expected), stream)) == sizeof(expected)) {
        /* Offset the actual buffers by one word to exercise 8-byte alignment. */
        _Alignas(16) uint64_t key[4] = {[0] = left, [3] = right};
        _Alignas(16) uint64_t schedule[90] = {[0] = left, [89] = right};
        memcpy(key + 1, expected, 16);
        memset(schedule + 1, 0xa5, 704);
        abi_ctx call = {
            .fn = (uintptr_t)crypto_aes128_ctr + AES_EXPAND_OFFSET,
            .arg = {(uintptr_t)(key + 1), (uintptr_t)(schedule + 1)},
            .paint = 1024, .status = UINT64_MAX, .fault = UINT64_MAX,
        };
        abi_call(&call);
        if (call.fault || call.status || call.stack > stack_bound ||
            key[0] != left || key[3] != right || memcmp(key + 1, expected, 16) ||
            schedule[0] != left || schedule[89] != right || check_planes(schedule + 1, expected)) {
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
    printf("%s passed %zu %s in all 11 round keys and 64 lanes\n", path, count, count == 1 ? "case" : "cases");
    return 0;
}

int main(int argc, char **argv) {
    if (argc != 4)
        return 2;
    uint64_t stack_bound = strtoull(argv[1], NULL, 10);
    return run_vectors(argv[2], stack_bound, 1) || run_vectors(argv[3], stack_bound, 386);
}
