#include <stdint.h>
#include <stdio.h>
#include <string.h>

extern uint64_t crypto_ed25519_verify(const void *, const void *, const void *, void *);
typedef struct {
    uint64_t fn, arg[5], paint, status, fault, stack, scratch[4], more[2];
} abi_record;
extern void abi_call(abi_record *);

static const uint64_t order[4] = {
    UINT64_C(0x5812631a5cf5d3ed), UINT64_C(0x14def9dea2f79cd6), 0, UINT64_C(0x1000000000000000)
};
static const uint64_t invalid_point[4] = {
    UINT64_C(0xffffffffffffffed), UINT64_MAX, UINT64_MAX, INT64_MAX
};
static const uint64_t identity[4] = {1};

typedef struct {
    uint64_t size, offset, count, unused;
    uint64_t signature[8], tail;
} overlapping_inputs;

enum test_case { SHARED_IDENTITY, SCALAR_LIMIT, INVALID_R, INVALID_KEY, NUM_CASES };

int main(void) {
    uint64_t largest = 0;
    for (unsigned tc = 0; tc < NUM_CASES; ++tc) {
        for (unsigned pattern = 0; pattern < 2; ++pattern) {
            overlapping_inputs in = {sizeof(in), 32, 64, UINT64_MAX, {1}, UINT64_MAX};
            uint64_t key[4] = {1};
            const uint64_t *key_ptr = tc == SHARED_IDENTITY ? in.signature : key;
            uint64_t status = 0, valid = tc == SHARED_IDENTITY;
            if (tc == SCALAR_LIMIT || tc == INVALID_KEY)
                memcpy(in.signature + 4, order, sizeof(order));
            if (tc == INVALID_R)
                memcpy(in.signature, invalid_point, sizeof(invalid_point));
            if (tc == INVALID_KEY) {
                memcpy(key, invalid_point, sizeof(key));
                status = 5;
            }
            overlapping_inputs before = in;
            const uint64_t sentinel = pattern ? UINT64_C(0xa55aa55aa55aa55a) : UINT64_C(0x5aa55aa55aa55aa5);
            uint64_t output[3] = {sentinel, sentinel, sentinel};
            abi_record call = {
                .fn = (uintptr_t)crypto_ed25519_verify,
                .arg = {(uintptr_t)key_ptr, (uintptr_t)&in, (uintptr_t)in.signature, (uintptr_t)&output[1]},
                .paint = 4096,
            };
            abi_call(&call);
            if (call.stack > largest)
                largest = call.stack;
            if (call.status != status || call.fault || call.stack > VERIFY_STACK_LIMIT ||
                output[0] != sentinel || output[2] != sentinel ||
                output[1] != (status ? sentinel : valid) ||
                memcmp(&in, &before, sizeof(in)) ||
                memcmp(key, tc == INVALID_KEY ? invalid_point : identity, sizeof(key))) {
                fprintf(stderr, "verify ABI case %u pattern %u: status %llu, flag %llu, ABI %llx, stack %llu\n",
                        tc, pattern, (unsigned long long)call.status, (unsigned long long)output[1],
                        (unsigned long long)call.fault, (unsigned long long)call.stack);
                return 1;
            }
        }
    }
    printf("PASS %u direct verifier cases with two output patterns, stack %llu/%d bytes\n",
           (unsigned)NUM_CASES, (unsigned long long)largest, VERIFY_STACK_LIMIT);
    return 0;
}
