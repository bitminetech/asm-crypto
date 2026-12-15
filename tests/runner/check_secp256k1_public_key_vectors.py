#!/usr/bin/env python3
"""Run the exported secp256k1 compressed public key derivation ABI on the five Linux build profiles."""
import argparse
from concurrent.futures import ThreadPoolExecutor
import subprocess
import sys
import tempfile
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
from check_bls_fp_neg_standard_vectors import ROOT


TARGETS = (
    ("linux-x86_64", "x86_64", "-march=x86-64", 1272, "x86_64-linux-gnu", "secp256k1.o", []),
    ("linux-x86_64-sha", "x86_64", "-march=x86-64", 1272, "x86_64-linux-gnu", "secp256k1.o", []),
    ("linux-arm64", "arm64", "-march=armv8-a", 1312, "aarch64-linux-gnu", "secp256k1.o", ["qemu-aarch64", "-cpu", "max"]),
    ("linux-arm64-sha", "arm64", "-march=armv8-a", 1312, "aarch64-linux-gnu", "secp256k1.o", ["qemu-aarch64", "-cpu", "max"]),
    ("linux-riscv64", "riscv64", "-march=rv64gc -mabi=lp64d", 1392, "riscv64-linux-gnu", "secp256k1.o", ["qemu-riscv64"]),
)


def cases():
    p = 2**256 - 2**32 - 977
    n = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141
    generator = (0x79BE667EF9DCBBAC55A06295CE870B07029BFCDB2DCE28D959F2815B16F81798,
                 0x483ADA7726A3C4655DA4FBFC0E1108A8FD17B448A68554199C47D08FFB10D4B8)

    def add(a, b):
        if a is None:
            return b
        x, y = a
        u, v = b
        slope = (3*x*x * pow(2*y, -1, p) if a == b else (v-y) * pow(u-x, -1, p)) % p
        z = (slope*slope - x - u) % p
        return z, (slope*(x-z) - y) % p

    powers = [generator]
    for _ in range(255):
        powers.append(add(powers[-1], powers[-1]))
    edges = [0, 1, 2, n-1, n, n+1, p, 2**256 - 1]
    for i in range(1, 63):
        edges.extend([1 << (4*i), 2**(4*i) - 1, n - 2**(4*i), n + 2**(2*i)])
    for scalar in edges:
        key = scalar.to_bytes(32, "big")
        if not 0 < scalar < n:
            yield key, 4, bytes([0xa5])*33
            continue
        point = None
        for i, power in enumerate(powers):
            if scalar >> i & 1:
                point = add(point, power)
        x, y = point
        yield key, 0, bytes([2 + y % 2]) + x.to_bytes(32, "big")


def source(vectors):
    def array(data):
        return "{ " + ", ".join(map(str, data)) + " }"

    rows = ["{ " + array(key) + ", " + str(status) + ", " + array(want) + " }"
            for key, status, want in vectors]
    return r"""
typedef unsigned long long u64;
extern u64 crypto_secp256k1_public_key(const unsigned char *, unsigned char *);
typedef struct {
  u64 fn, arg[5], paint, status, fault, stack, scratch[4], more[2];
} abi_ctx;
extern void abi_call(abi_ctx *);

void crypto_hmac_sha256(void) { __builtin_trap(); }
typedef unsigned char byte;
static const struct { byte key[32], status, want[33]; } vectors[] = {
ROWS
};

static int run(void) {
  for (unsigned row = 0; row < sizeof(vectors) / sizeof(vectors[0]); ++row) {
    _Alignas(16) byte key[32], output[65];
    for (unsigned i = 0; i < 32; ++i) key[i] = vectors[row].key[i];
    for (unsigned i = 0; i < 65; ++i) output[i] = 0xa5;
    abi_ctx ctx;
    ctx.fn = (u64)crypto_secp256k1_public_key;
    ctx.arg[0] = (u64)key;
    ctx.arg[1] = (u64)(output + 16);
    ctx.arg[2] = 0;
    ctx.arg[3] = 0;
    ctx.arg[4] = ctx.more[0] = ctx.more[1] = 0;
    ctx.paint = 4096;
    abi_call(&ctx);
    if (ctx.status != vectors[row].status) return 1;
    if (ctx.fault != 0) return 5;
    if (ctx.stack > STACK_BYTES) return 6;
    for (unsigned i = 0; i < 32; ++i) if (key[i] != vectors[row].key[i]) return 2;
    for (unsigned i = 0; i < 33; ++i) if (output[i+16] != vectors[row].want[i]) return 3;
    for (unsigned i = 0; i < 16; ++i) if (output[i] != 0xa5 || output[i+49] != 0xa5) return 4;
  }
  return 0;
}

#if defined(__x86_64__)
__attribute__((force_align_arg_pointer))
#endif
void _start(void) {
  long result = run();
#if defined(__x86_64__)
  __asm__ volatile("syscall" : : "a"(60L), "D"(result) : "rcx", "r11", "memory");
#elif defined(__aarch64__)
  register long x0 __asm__("x0") = result;
  register long x8 __asm__("x8") = 93;
  __asm__ volatile("svc 0" : : "r"(x0), "r"(x8) : "memory");
#elif defined(__riscv)
  register long a0 __asm__("a0") = result;
  register long a7 __asm__("a7") = 93;
  __asm__ volatile("ecall" : : "r"(a0), "r"(a7) : "memory");
#endif
  __builtin_unreachable();
}
""".replace("ROWS", ",\n".join(rows))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--build", type=Path, default=ROOT / "build")
    parser.add_argument("--reference-input", type=Path)
    args = parser.parse_args()
    build = args.build
    vectors = list(cases())

    if args.reference_input:
        args.reference_input.write_bytes(b"".join(key + bytes([status]) + want
                                                   for key, status, want in vectors))

    def check(target):
        profile, isa, march, stack, triple, member, runner = target
        with tempfile.TemporaryDirectory(prefix="secp256k1-public-key-vectors-") as temp:
            directory = Path(temp)
            cfile = directory / "vectors.c"
            cfile.write_text(source(vectors).replace("STACK_BYTES", str(stack)))
            platform = profile.removesuffix("-sha")
            archive = "libasm-crypto-sha.a" if profile.endswith("-sha") else "libasm-crypto.a"
            raw = subprocess.check_output(["llvm-ar", "p", build / platform / archive, member])
            obj = directory / "vectors.o"
            obj.write_bytes(raw)
            exe = directory / "vectors"
            subprocess.run([
                "clang", "--target=" + triple, *march.split(), "-fuse-ld=lld", "-O2", "-Werror",
                "-ffreestanding", "-fno-builtin", "-nostdlib", "-static", "-Wl,-e,_start",
                "-I" + str(ROOT / "platform" / "linux"),
                str(cfile), str(ROOT / "tests" / "runner" / f"abi_{isa}.s"),
                str(obj), "-o", str(exe),
            ], check=True)
            subprocess.run([*runner, str(exe)], check=True)
            return f"{profile}: {len(vectors)} direct ABI vectors passed"

    def check_isa(isa):
        return [check(target) for target in TARGETS if target[1] == isa]

    with ThreadPoolExecutor(max_workers=3) as pool:
        for results in pool.map(check_isa, ("x86_64", "arm64", "riscv64")):
            for result in results:
                print(result, flush=True)


if __name__ == "__main__":
    main()
