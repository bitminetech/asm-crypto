#include <stdint.h>
#include <stdio.h>
#include <string.h>

uint64_t crypto_bls_g1_decode(const void *bytes, void *point);
uint64_t crypto_bls_g1_compress(const void *point, void *bytes);

static int rejected(const char *name, const uint8_t bytes[48]) {
    _Alignas(8) uint8_t input[48];
    _Alignas(8) uint8_t guarded[8 + 144 + 8];
    uint8_t before[sizeof(guarded)];

    memcpy(input, bytes, sizeof(input));
    for (size_t i = 0; i < sizeof(guarded); i++) guarded[i] = (uint8_t)(i * 97 + 31);
    memcpy(before, guarded, sizeof(guarded));

    if (crypto_bls_g1_decode(input, guarded + 8) != 10 ||
        memcmp(guarded, before, sizeof(guarded)) != 0 ||
        memcmp(input, bytes, sizeof(input)) != 0) {
        fprintf(stderr, "%s: expected status 10 and unchanged memory\n", name);
        return 0;
    }
    printf("PASS %s rollback\n", name);
    return 1;
}

static int accepted(const char *name, const uint8_t bytes[48]) {
    _Alignas(8) uint8_t input[48];
    _Alignas(8) uint8_t first[144];
    _Alignas(8) uint8_t second[144];
    _Alignas(8) uint8_t encoded[48];

    memcpy(input, bytes, sizeof(input));
    memset(first, 0x25, sizeof(first));
    memset(second, 0xc1, sizeof(second));

    if (crypto_bls_g1_decode(input, first) != 0 ||
        crypto_bls_g1_decode(input, second) != 0 ||
        memcmp(first, second, sizeof(first)) != 0 ||
        memcmp(input, bytes, sizeof(input)) != 0 ||
        crypto_bls_g1_compress(first, encoded) != 0 ||
        memcmp(encoded, bytes, sizeof(encoded)) != 0) {
        fprintf(stderr, "%s: expected a stable result and exact compressed round trip\n", name);
        return 0;
    }
    printf("PASS %s round trip\n", name);
    return 1;
}

int main(void) {
    static const uint8_t missing_flag[48] = {0};
    static const uint8_t signed_infinity[48] = {0xe0};
    static const uint8_t infinity_payload[48] = {0xc0, 1};
    /* x = 0 has y = ±2 on E1, with order 3. */
    static const uint8_t outside_subgroup[48] = {0x80};
    static const uint8_t modulus[48] = {
        0x9a, 0x01, 0x11, 0xea, 0x39, 0x7f, 0xe6, 0x9a,
        0x4b, 0x1b, 0xa7, 0xb6, 0x43, 0x4b, 0xac, 0xd7,
        0x64, 0x77, 0x4b, 0x84, 0xf3, 0x85, 0x12, 0xbf,
        0x67, 0x30, 0xd2, 0xa0, 0xf6, 0xb0, 0xf6, 0x24,
        0x1e, 0xab, 0xff, 0xfe, 0xb1, 0x53, 0xff, 0xff,
        0xb9, 0xfe, 0xff, 0xff, 0xff, 0xff, 0xaa, 0xab
    };
    static const uint8_t infinity[48] = {0xc0};
    static const uint8_t generator[48] = {
        0x97, 0xf1, 0xd3, 0xa7, 0x31, 0x97, 0xd7, 0x94,
        0x26, 0x95, 0x63, 0x8c, 0x4f, 0xa9, 0xac, 0x0f,
        0xc3, 0x68, 0x8c, 0x4f, 0x97, 0x74, 0xb9, 0x05,
        0xa1, 0x4e, 0x3a, 0x3f, 0x17, 0x1b, 0xac, 0x58,
        0x6c, 0x55, 0xe8, 0x3f, 0xf9, 0x7a, 0x1a, 0xef,
        0xfb, 0x3a, 0xf0, 0x0a, 0xdb, 0x22, 0xc6, 0xbb
    };
    int ok = 1;
    ok &= rejected("missing compression flag", missing_flag);
    ok &= rejected("signed infinity", signed_infinity);
    ok &= rejected("nonzero infinity payload", infinity_payload);
    ok &= rejected("noncanonical Fp element", modulus);
    ok &= rejected("on-curve point outside G1", outside_subgroup);
    ok &= accepted("canonical infinity", infinity);
    ok &= accepted("G1 generator", generator);
    return !ok;
}
