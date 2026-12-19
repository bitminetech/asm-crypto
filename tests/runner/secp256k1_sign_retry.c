/* Fault-injection test for cases that the pinned RFC 6979 vectors cannot
 * practically exercise. Only HMAC is replaced. The signer and all curve
 * operations are the linked core implementations. */
#include <stdint.h>
#include <stdio.h>
#include <string.h>

typedef unsigned char byte;
typedef uint64_t u64;
extern u64 crypto_secp256k1_sign(const byte *, const byte *, byte *);

static unsigned calls, first, bad, zero_s;
static const byte order[32] = {
    0xff,0xff,0xff,0xff,0xff,0xff,0xff,0xff,0xff,0xff,0xff,0xff,0xff,0xff,0xff,0xfe,
    0xba,0xae,0xdc,0xe6,0xaf,0x48,0xa0,0x3b,0xbf,0xd2,0x5e,0x8c,0xd0,0x36,0x41,0x41
};
static const byte gx[32] = {
    0x79,0xbe,0x66,0x7e,0xf9,0xdc,0xbb,0xac,0x55,0xa0,0x62,0x95,0xce,0x87,0x0b,0x07,
    0x02,0x9b,0xfc,0xdb,0x2d,0xce,0x28,0xd9,0x59,0xf2,0x81,0x5b,0x16,0xf8,0x17,0x98
};

u64 crypto_hmac_sha256(const u64 *key, const u64 *message, u64 *scratch, byte *out) {
    static const unsigned seed[] = {97, 32, 97, 32}, round[] = {32, 33, 32};
    unsigned i = calls++;
    unsigned n = i < 4 ? seed[i] : round[(i - 4) % 3];
    const byte *data = (const byte *)message + 24;
    if (key[0] != 56 || key[1] != 24 || key[2] != 32 || message[0] != 128 ||
        message[1] != 24 || message[2] != n || scratch[0] != 200 ||
        (n != 32 && data[32] != (i == 2))) bad = 1;
    memset(out, 0, 32);
    if (i >= 4 && (i - 4) % 3 == 0) {
        unsigned j = (i - 4) / 3;
        if (zero_s || j == first) out[31] = 1;
        else if (j > first) out[31] = 2;
        else if (j % 2) memcpy(out, order, 32);
    }
    return 0;
}

int main(void) {
    _Alignas(8) byte key[32] = {0}, hash[32] = {0}, sig[64], expected[64];
    key[31] = 1;
    for (first = 0; first <= 17; ++first) {
        calls = bad = 0;
        zero_s = first == 17;
        memset(sig, 0xa5, sizeof sig);
        memset(expected, 0xa5, sizeof expected);
        if (first < 16) {
            /* d = k = 1 and e = 0 give r = s = G.x, already low. */
            memcpy(expected, gx, 32);
            memcpy(expected + 32, gx, 32);
        }
        if (zero_s) {
            /* For d = k = 1, e = n - G.x forces a zero s on every draw. */
            unsigned borrow = 0;
            for (int j = 31; j >= 0; --j) {
                unsigned sub = gx[j] + borrow;
                hash[j] = (byte)(order[j] - sub);
                borrow = order[j] < sub;
            }
        }
        u64 status = crypto_secp256k1_sign(key, hash, sig);
        if (calls != 52 || bad || status != (first < 16 ? 0 : 22) ||
            memcmp(sig, expected, sizeof sig)) {
            fprintf(stderr, "retry case %u failed after %u HMAC calls\n", first, calls);
            return 1;
        }
    }
    puts("16 selection positions and two exhaustion cases passed");
    return 0;
}
