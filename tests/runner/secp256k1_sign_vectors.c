/* Exercise the core ABI using the records from check_secp256k1_sign_vectors.py. */
#include <stdint.h>
#include <stdio.h>
#include <string.h>

typedef uint64_t u64;
typedef unsigned char byte;
typedef struct {
    u64 fn, arg[5], paint, status, fault, stack, scratch[4], more[2];
} abi_ctx;

#if defined(_WIN32) && defined(__x86_64__)
#define CORE __attribute__((sysv_abi))
#else
#define CORE
#endif

extern CORE void abi_call(abi_ctx *);
extern CORE u64 crypto_secp256k1_sign(const byte *, const byte *, byte *);
extern CORE u64 crypto_secp256k1_verify(const byte *, const byte *, const byte *, u64 *);

static int check(const char *file, int signing) {
    FILE *f = fopen(file, "rb");
    if (!f) return 1;
    unsigned size = signing ? 136 : 145, count = signing ? 161 : 897;
    unsigned keylen = signing ? 32 : 33, outlen = signing ? 64 : 8;
    unsigned statusoff = size - outlen - 8;
    unsigned bound = signing ? SIGN_STACK : VERIFY_STACK;
    byte row[145];
    for (unsigned i = 0; i < count; ++i) {
        _Alignas(8) byte key[33], hash[32], sig[64], out[96], want[96];
        if (fread(row, 1, size, f) != size) return 2;
        memcpy(key, row, keylen);
        memcpy(hash, row + keylen, 32);
        if (!signing) memcpy(sig, row + 65, 64);
        u64 status;
        memcpy(&status, row + statusoff, 8);
        memset(out, 0xa5, sizeof out);
        memcpy(want, out, sizeof out);
        if (!status) memcpy(want + 16, row + statusoff + 8, outlen);
        abi_ctx ctx = {0};
        ctx.fn = signing ? (u64)crypto_secp256k1_sign : (u64)crypto_secp256k1_verify;
        ctx.arg[0] = (u64)key;
        ctx.arg[1] = (u64)hash;
        if (!signing) ctx.arg[2] = (u64)sig;
        ctx.arg[signing ? 2 : 3] = (u64)(out + 16);
        ctx.paint = 4096;
        abi_call(&ctx);
        if (ctx.status != status || ctx.fault || ctx.stack > bound ||
            memcmp(key, row, keylen) || memcmp(hash, row + keylen, 32) ||
            (!signing && memcmp(sig, row + 65, 64)) || memcmp(out, want, sizeof out)) {
            fprintf(stderr, "%s record %u status %llu fault %llu stack %llu\n",
                    file, i, (unsigned long long)ctx.status, (unsigned long long)ctx.fault,
                    (unsigned long long)ctx.stack);
            return 3;
        }
    }
    if (fgetc(f) != EOF || ferror(f)) return 4;
    fclose(f);
    printf("%s passed %u records\n", file, count);
    return 0;
}

int main(int argc, char **argv) {
    if (argc != 3) return 1;
    return check(argv[1], 1) || check(argv[2], 0);
}
