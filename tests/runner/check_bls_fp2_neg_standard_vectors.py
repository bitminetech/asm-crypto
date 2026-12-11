#!/usr/bin/env python3
"""Check all five Linux profiles against independently computed canonical vectors."""
from pathlib import Path
import random
import subprocess
import tempfile

from check_bls_fp_neg_standard_vectors import P, ROOT, globalize, limbs


def main():
    rng = random.Random(381)
    pairs = [(0, 0), (0, P - 1), (P - 1, 0), (1, P - 2), (P - 1, P - 1)]
    pairs.extend(((1 << n) - 1, 1 << n) for n in (32, 64, 128, 192, 256, 320, 380))
    pairs.extend((rng.randrange(P), rng.randrange(P)) for _ in range(64))
    rows = ",\n".join(
        "{{%s, %s}, {%s, %s}}" % (limbs(a), limbs(b), limbs(-a % P), limbs(-b % P))
        for a, b in pairs
    )
    source = r"""
typedef unsigned long long u64;
extern u64 crypto_bls_fp2_neg(const u64 *, u64 *);
extern void crypto_bls_fp2_neg_legacy(u64 *, const u64 *);
extern u64 crypto_bls_g2_neg(const u64 *, u64 *);
void crypto_sha256(void) { __builtin_trap(); }
static const struct { u64 input[12], want[12]; } vectors[] = {
ROWS
};
static const u64 guard = 0xd9fb83aebbe2237cULL;

static unsigned run(void) {
  for (unsigned row = 0; row < sizeof(vectors) / sizeof(vectors[0]); ++row) {
    u64 input[14], output[14], legacy[14], alias[14];
    u64 point[38], g2[38], g2_alias[38];
    input[0] = output[0] = legacy[0] = alias[0] = guard;
    input[13] = output[13] = legacy[13] = alias[13] = guard;
    point[0] = g2[0] = g2_alias[0] = guard;
    point[37] = g2[37] = g2_alias[37] = guard;
    for (unsigned i = 0; i < 12; ++i) {
      input[i + 1] = alias[i + 1] = vectors[row].input[i];
      output[i + 1] = legacy[i + 1] = ~vectors[row].want[i];
      point[i + 1] = vectors[(row + 1) % VECTOR_COUNT].input[i];
      point[i + 25] = vectors[(row + 2) % VECTOR_COUNT].input[i];
      point[i + 13] = vectors[row].input[i];
    }
    for (unsigned i = 1; i <= 36; ++i) {
      g2_alias[i] = point[i];
      g2[i] = ~point[i];
    }
    if (crypto_bls_fp2_neg(input + 1, output + 1) != 0) return 1;
    crypto_bls_fp2_neg_legacy(legacy + 1, input + 1);
    crypto_bls_fp2_neg_legacy(alias + 1, alias + 1);
    if (crypto_bls_g2_neg(point + 1, g2 + 1) != 0) return 7;
    crypto_bls_fp2_neg_legacy(g2_alias + 13, g2_alias + 13);
    for (unsigned i = 0; i < 12; ++i) {
      if (input[i + 1] != vectors[row].input[i] ||
          output[i + 1] != vectors[row].want[i]) return 2;
      if (legacy[i + 1] != vectors[row].want[i] ||
          alias[i + 1] != vectors[row].want[i]) return 3;
    }
    for (unsigned i = 0; i < 36; ++i) {
      unsigned other = (row + (i < 12 ? 1 : 2)) % VECTOR_COUNT;
      u64 expected = (i >= 12 && i < 24)
        ? vectors[row].want[i - 12] : vectors[other].input[i % 12];
      if (g2[i + 1] != expected || g2_alias[i + 1] != expected) return 4;
      u64 saved = (i >= 12 && i < 24)
        ? vectors[row].input[i - 12] : vectors[other].input[i % 12];
      if (point[i + 1] != saved) return 5;
    }
    if (input[0] != guard || input[13] != guard ||
        output[0] != guard || output[13] != guard ||
        legacy[0] != guard || legacy[13] != guard ||
        alias[0] != guard || alias[13] != guard ||
        point[0] != guard || point[37] != guard ||
        g2[0] != guard || g2[37] != guard ||
        g2_alias[0] != guard || g2_alias[37] != guard) return 6;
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
""".replace("ROWS", rows).replace("VECTOR_COUNT", str(len(pairs)))
    targets = [
        ("linux-x86_64", "x86_64-linux-gnu", "bls12381.o", []),
        ("linux-x86_64-sha", "x86_64-linux-gnu", "bls12381x.o", []),
        ("linux-arm64", "aarch64-linux-gnu", "bls12381.o", ["qemu-aarch64", "-cpu", "max"]),
        ("linux-arm64-sha", "aarch64-linux-gnu", "bls12381.o", ["qemu-aarch64", "-cpu", "max"]),
        ("linux-riscv64", "riscv64-linux-gnu", "bls12381.o", ["qemu-riscv64"]),
    ]
    with tempfile.TemporaryDirectory(prefix="bls-fp2-neg-vectors-") as temp:
        directory = Path(temp)
        cfile = directory / "vectors.c"
        cfile.write_text(source)
        for profile, triple, member, runner in targets:
            platform = profile.removesuffix("-sha")
            archive = "libasm-crypto-sha.a" if profile.endswith("-sha") else "libasm-crypto.a"
            raw = subprocess.check_output(["llvm-ar", "p", str(ROOT / "build" / platform / archive), member])
            symbols = (b"crypto_bls_fp2_neg", b"crypto_bls_fp2_neg_legacy", b"crypto_bls_g2_neg")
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
            print(f"{profile}: {len(pairs)} standard, legacy and G2 vectors passed", flush=True)


if __name__ == "__main__":
    main()
