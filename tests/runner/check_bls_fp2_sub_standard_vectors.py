#!/usr/bin/env python3
"""Run the private Fp2 subtraction ABI on the five Linux build profiles."""
import random
import subprocess
import tempfile
from pathlib import Path

from check_bls_fp_neg_standard_vectors import P, ROOT, globalize, limbs

TARGETS = (
    ("linux-x86_64", "x86_64", "-march=x86-64", 40, "x86_64-linux-gnu", "bls12381.o", []),
    ("linux-x86_64-sha", "x86_64", "-march=x86-64", 40, "x86_64-linux-gnu", "bls12381x.o", []),
    ("linux-arm64", "arm64", "-march=armv8-a", 48, "aarch64-linux-gnu", "bls12381.o", ["qemu-aarch64", "-cpu", "max"]),
    ("linux-arm64-sha", "arm64", "-march=armv8-a", 48, "aarch64-linux-gnu", "bls12381.o", ["qemu-aarch64", "-cpu", "max"]),
    ("linux-riscv64", "riscv64", "-march=rv64gc -mabi=lp64d", 32, "riscv64-linux-gnu", "bls12381.o", ["qemu-riscv64"]),
)


def cases():
    rng = random.Random(381)
    yield 0, (0, 0), (0, 0)
    yield 0, (P - 1, 2), (1, P - 1)
    yield 0, (P - 1, P - 2), (P - 1, 1)
    for bits in (32, 64, 128, 192, 256, 320, 380):
        boundary = 1 << bits
        yield 0, (boundary, boundary - 1), (1, boundary)
        yield 0, (0, boundary), (boundary, 1)
    for _ in range(64):
        a = rng.randrange(P), rng.randrange(P)
        b = rng.randrange(P), rng.randrange(P)
        yield 0, a, b
        yield 12, a, a
    for distance in range(1, 12):
        for sign in (-1, 1):
            for _ in range(12):
                words = [rng.getrandbits(64) for _ in range(12 + distance)]
                for top in (5, 11, distance + 5, distance + 11):
                    words[top] = rng.randrange(P >> 320)
                def coefficients(start):
                    return tuple(sum(words[base + limb] << (64 * limb) for limb in range(6))
                                 for base in (start, start + 6))
                left, right = coefficients(0), coefficients(distance)
                if sign < 0:
                    left, right = right, left
                yield sign * distance, left, right


def source(vectors):
    rows = []
    for overlap, a, b in vectors:
        result = [(x - y) % P for x, y in zip(a, b)]
        rows.append("{%d, {%s}, {%s}, {%s}}" % (
            overlap, ", ".join(map(limbs, a)), ", ".join(map(limbs, b)),
            ", ".join(map(limbs, result))))
    return r"""
typedef unsigned long long u64;
extern u64 crypto_bls_fp2_sub(const u64 *, const u64 *, u64 *);
typedef struct {
  u64 fn, arg[5], paint, status, fault, stack, scratch[4], more[2];
} abi_ctx;
extern void abi_call(abi_ctx *);

void crypto_sha256(void) { __builtin_trap(); }
static const struct { int overlap; u64 a[12], b[12], want[12]; } vectors[] = {
ROWS
};
static const u64 guard = 0xd9fb83aebbe2237cULL;

static int run(void) {
  for (unsigned row = 0; row < sizeof(vectors) / sizeof(vectors[0]); ++row) {
    u64 input[25], separate[14], output[14];
    u64 *a = input + 1;
    u64 *b = separate + 1;
    input[0] = input[24] = separate[0] = separate[13] = guard;
    output[0] = output[13] = guard;
    int overlap = vectors[row].overlap;
    if (overlap == 12) b = a;
    else if (overlap > 0) b = a + overlap;
    else if (overlap < 0) { b = a; a -= overlap; }
    for (unsigned i = 0; i < 12; ++i) {
      a[i] = vectors[row].a[i];
      output[i + 1] = ~vectors[row].want[i];
    }
    for (unsigned i = 0; i < 12; ++i) b[i] = vectors[row].b[i];
    abi_ctx ctx;
    ctx.fn = (u64)crypto_bls_fp2_sub;
    ctx.arg[0] = (u64)a;
    ctx.arg[1] = (u64)b;
    ctx.arg[2] = (u64)(output + 1);
    ctx.arg[3] = ctx.arg[4] = ctx.more[0] = ctx.more[1] = 0;
    ctx.paint = 4096;
    abi_call(&ctx);
    if (ctx.status != 0) return 1;
    if (ctx.fault != 0 || ctx.stack != STACK_BYTES) return 5;
    for (unsigned i = 0; i < 12; ++i) {
      if (a[i] != vectors[row].a[i] || b[i] != vectors[row].b[i]) return 2;
      if (output[i + 1] != vectors[row].want[i]) return 3;
    }
    if (input[0] != guard || input[24] != guard || separate[0] != guard ||
        separate[13] != guard || output[0] != guard || output[13] != guard) return 4;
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
    vectors = list(cases())
    with tempfile.TemporaryDirectory(prefix="bls-fp2-sub-vectors-") as temp:
        directory = Path(temp)
        cfile = directory / "vectors.c"
        for profile, isa, march, stack, triple, member, runner in TARGETS:
            cfile.write_text(source(vectors).replace("STACK_BYTES", str(stack)))
            platform = profile.removesuffix("-sha")
            archive = "libasm-crypto-sha.a" if profile.endswith("-sha") else "libasm-crypto.a"
            raw = subprocess.check_output(["llvm-ar", "p", ROOT / "build" / platform / archive, member])
            obj = directory / "vectors.o"
            obj.write_bytes(globalize(raw, b"crypto_bls_fp2_sub"))
            exe = directory / "vectors"
            subprocess.run([
                "clang", "--target=" + triple, *march.split(), "-fuse-ld=lld", "-O2", "-Werror",
                "-ffreestanding", "-fno-builtin", "-nostdlib", "-static", "-Wl,-e,_start",
                "-I" + str(ROOT / "platform" / "linux"),
                str(cfile), str(ROOT / "tests" / "runner" / f"abi_{isa}.s"),
                str(obj), "-o", str(exe),
            ], check=True)
            subprocess.run([*runner, str(exe)], check=True)
            print(f"{profile}: {len(vectors)} direct ABI vectors passed", flush=True)


if __name__ == "__main__":
    main()
