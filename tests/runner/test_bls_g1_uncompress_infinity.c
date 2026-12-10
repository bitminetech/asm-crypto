/* Independent malformed-infinity cases, exercised through the exported G1 decoder. */
#include <stdint.h>
#include <stdio.h>
#include <string.h>

extern uint64_t crypto_bls_g1_decode(const void *bytes, void *point);

int main(void) {
    _Alignas(8) unsigned char input[48], original[48], output[160];
    static const unsigned char values[] = {1, 0x80, 0xff};
    memset(input, 0, sizeof input);
    input[0] = 0xc0;
    memset(output, 0xa5, sizeof output);
    if (crypto_bls_g1_decode(input, output + 8) != 0) return 1;
    for (unsigned i = 1; i < sizeof input; ++i) {
        for (unsigned j = 0; j < sizeof values; ++j) {
            memset(input, 0, sizeof input);
            input[0] = 0xc0;
            input[i] = values[j];
            memcpy(original, input, sizeof input);
            memset(output, 0xa5, sizeof output);
            if (crypto_bls_g1_decode(input, output + 8) != 10 ||
                memcmp(input, original, sizeof input) != 0) {
                fprintf(stderr, "bad result at input[%u]=%u\n", i, values[j]);
                return 1;
            }
            for (unsigned k = 0; k < sizeof output; ++k) {
                if (output[k] != 0xa5) {
                    fprintf(stderr, "output changed at input[%u]=%u byte %u\n", i, values[j], k);
                    return 1;
                }
            }
        }
    }
    puts("PASS valid infinity and 141 malformed infinity encodings with rollback");
    return 0;
}
