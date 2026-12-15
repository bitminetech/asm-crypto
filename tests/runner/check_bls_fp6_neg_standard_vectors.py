#!/usr/bin/env python3
"""Check all five Linux profiles against independently computed canonical vectors."""
from pathlib import Path
import random
import subprocess
import tempfile

from check_bls_fp_neg_standard_vectors import P, ROOT, globalize, limbs


def main():
    rng = random.Random(381)
    coefficients = [0, P - 1, 1, (1 << 320) - 1, 1 << 320, P - 2]
    vectors = [[0] * 6, coefficients]
    vectors.extend(coefficients[i:] + coefficients[:i] for i in range(1, 6))
    vectors.extend([rng.randrange(P) for _ in range(6)] for _ in range(64))
    rows = ",\n".join(
        "{{%s}, {%s}}" % (", ".join(map(limbs, values)),
                         ", ".join(limbs(-value % P) for value in values))
        for values in vectors
    )
    source = r"""
typedef unsigned long long u64;
extern u64 crypto_bls_fp6_neg(const u64 *, u64 *);
extern u64 crypto_bls_fp12_conjugate(const u64 *, u64 *);
extern u64 crypto_bls_fp12_inverse(const u64 *, u64 *);
extern u64 crypto_bls_fp12_mul(const u64 *, const u64 *, u64 *);
void crypto_sha256(void) { __builtin_trap(); }

static const struct { u64 input[36], want[36]; } vectors[] = {
ROWS
};
static const u64 one[72] = {MONTGOMERY_ONE};
static const u64 guard = 0xd9fb83aebbe2237cULL;

static unsigned run(void) {
  for (unsigned row = 0; row < sizeof(vectors) / sizeof(vectors[0]); ++row) {
    u64 input[38], output[38], conjugate[74], roundTrip[74], fp12[74];
    u64 inverse[74], product[72];
    inverse[0] = inverse[73] = guard;
    input[0] = input[37] = output[0] = output[37] = guard;
    conjugate[0] = conjugate[73] = roundTrip[0] = roundTrip[73] = fp12[0] = fp12[73] = guard;
    for (unsigned i = 0; i < 36; ++i) {
      input[i + 1] = vectors[row].input[i];
      output[i + 1] = ~vectors[row].want[i];
      fp12[i + 1] = vectors[(row + 1) % VECTOR_COUNT].input[i];
      fp12[i + 37] = input[i + 1];
      conjugate[i + 1] = ~fp12[i + 1];
      conjugate[i + 37] = ~vectors[row].want[i];
      roundTrip[i + 1] = ~fp12[i + 1];
      roundTrip[i + 37] = ~fp12[i + 37];
    }
    if (crypto_bls_fp6_neg(input + 1, output + 1) != 0) return 1;
    if (crypto_bls_fp12_conjugate(fp12 + 1, conjugate + 1) != 0 ||
        crypto_bls_fp12_conjugate(conjugate + 1, roundTrip + 1) != 0) return 8;
    for (unsigned i = 0; i < 36; ++i) {
      if (input[i + 1] != vectors[row].input[i] ||
          output[i + 1] != vectors[row].want[i]) return 2;
      if (fp12[i + 1] != vectors[(row + 1) % VECTOR_COUNT].input[i] ||
          fp12[i + 37] != vectors[row].input[i] ||
          conjugate[i + 1] != fp12[i + 1] ||
          roundTrip[i + 1] != fp12[i + 1] ||
          conjugate[i + 37] != vectors[row].want[i] ||
          roundTrip[i + 37] != fp12[i + 37]) return 3;
    }
    if (crypto_bls_fp12_inverse(fp12 + 1, inverse + 1) != 0) return 5;
    if (crypto_bls_fp12_mul(fp12 + 1, inverse + 1, product) != 0) return 9;
    for (unsigned i = 0; i < 72; ++i)
      if (product[i] != one[i]) return 6;
    if (inverse[0] != guard || inverse[73] != guard) return 7;
    if (input[0] != guard || input[37] != guard ||
        output[0] != guard || output[37] != guard ||
        conjugate[0] != guard || conjugate[73] != guard ||
        roundTrip[0] != guard || roundTrip[73] != guard ||
        fp12[0] != guard || fp12[73] != guard) return 4;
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
""".replace("ROWS", rows).replace("VECTOR_COUNT", str(len(vectors))).replace("MONTGOMERY_ONE", limbs((1 << 384) % P))
    targets = [
        ("linux-x86_64", "x86_64-linux-gnu", "bls12381.o", []),
        ("linux-x86_64-sha", "x86_64-linux-gnu", "bls12381x.o", []),
        ("linux-arm64", "aarch64-linux-gnu", "bls12381.o", ["qemu-aarch64", "-cpu", "max"]),
        ("linux-arm64-sha", "aarch64-linux-gnu", "bls12381.o", ["qemu-aarch64", "-cpu", "max"]),
        ("linux-riscv64", "riscv64-linux-gnu", "bls12381.o", ["qemu-riscv64"]),
    ]
    with tempfile.TemporaryDirectory(prefix="bls-fp6-neg-vectors-") as temp:
        directory = Path(temp)
        cfile = directory / "vectors.c"
        cfile.write_text(source)
        for profile, triple, member, runner in targets:
            platform = profile.removesuffix("-sha")
            archive = "libasm-crypto-sha.a" if profile.endswith("-sha") else "libasm-crypto.a"
            raw = subprocess.check_output(["llvm-ar", "p", str(ROOT / "build" / platform / archive), member])
            symbols = (b"crypto_bls_fp6_neg", b"crypto_bls_fp12_conjugate",
                       b"crypto_bls_fp12_inverse", b"crypto_bls_fp12_mul")
            for symbol in symbols:
                raw = globalize(raw, symbol)
            obj = directory / "vectors.o"
            obj.write_bytes(raw)
            exe = directory / "vectors"
            subprocess.run([
                "clang", "--target=" + triple, "-fuse-ld=lld", "-O2", "-Werror",
                "-ffreestanding", "-fno-builtin", "-nostdlib", "-static", "-Wl,-e,_start",
                str(cfile), str(obj), "-o", str(exe),
            ], check=True)
            subprocess.run([*runner, str(exe)], check=True)
            print(f"{profile}: {len(vectors)} Fp6 negation, Fp12 conjugation and Fp12 inverse vectors passed", flush=True)


if __name__ == "__main__":
    main()
