#!/usr/bin/env python3
"""Run the local G2 scalar multiplication ABI on the five Linux build profiles."""
import argparse
import subprocess
import sys
import tempfile
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
from check_bls_fp_neg_standard_vectors import ROOT, globalize, limbs

sys.path.insert(0, str(ROOT / "tests" / "generator"))
from bls_g2_mul_vectors import vectors

TARGETS = (
    ("linux-x86_64", "x86_64", "-march=x86-64", 3104, "x86_64-linux-gnu", "bls12381.o", []),
    ("linux-x86_64-sha", "x86_64", "-march=x86-64", 3104, "x86_64-linux-gnu", "bls12381x.o", []),
    ("linux-arm64", "arm64", "-march=armv8-a", 3264, "aarch64-linux-gnu", "bls12381.o", ["qemu-aarch64", "-cpu", "max"]),
    ("linux-arm64-sha", "arm64", "-march=armv8-a", 3264, "aarch64-linux-gnu", "bls12381.o", ["qemu-aarch64", "-cpu", "max"]),
    ("linux-riscv64", "riscv64", "-march=rv64gc -mabi=lp64d", 3312, "riscv64-linux-gnu", "bls12381.o", ["qemu-riscv64"]),
)


def source(vectors):
    rows = []
    for a, b, result in vectors:
        rows.append("{ {%s}, {%s}, {%s} }" % (", ".join(map(limbs, a)), ", ".join(f"0x{b >> i & ((1 << 64) - 1):016x}ULL" for i in range(0, 256, 64)), ", ".join(map(limbs, result))))
    return r"""
typedef unsigned long long u64;
extern u64 crypto_bls_g2_mul(const u64 *, const u64 *, u64 *);
typedef struct {
  u64 fn, arg[5], paint, status, fault, stack, scratch[4], more[2];
} abi_ctx;
extern void abi_call(abi_ctx *);

void crypto_sha256(void) { __builtin_trap(); }
static const struct { u64 a[36]; u64 b[4]; u64 want[36]; } vectors[] = {
ROWS
};
static const u64 guard = 0xd9fb83aebbe2237cULL;

static int run(void) {
  for (unsigned row = 0; row < sizeof(vectors) / sizeof(vectors[0]); ++row) {
    u64 input[38], other[6], output[38];
    u64 *a = input + 1;
    u64 *b = other + 1;
    other[0] = other[5] = guard;
    u64 *out = output + 1;
    output[0] = output[37] = guard;
    input[0] = input[37] = guard;
    for (unsigned i = 0; i < 36; ++i) a[i] = vectors[row].a[i];
    for (unsigned i = 0; i < 4; ++i) b[i] = vectors[row].b[i];
    for (unsigned i = 0; i < 36; ++i) out[i] = guard ^ i ^ row;
    abi_ctx ctx;
    ctx.fn = (u64)crypto_bls_g2_mul;
    ctx.arg[0] = (u64)a;
    ctx.arg[1] = (u64)b;
    ctx.arg[2] = (u64)out;
    ctx.arg[3] = ctx.arg[4] = ctx.more[0] = ctx.more[1] = 0;
    ctx.paint = 4096;
    abi_call(&ctx);
    if (ctx.status != 0) return 1;
    if (ctx.fault != 0) return 5;
    if (ctx.stack > STACK_BYTES) return 6;
    for (unsigned i = 0; i < 36; ++i) {
      if (out[i] != vectors[row].want[i]) return 3;
      if (a[i] != vectors[row].a[i] || (i < 4 && b[i] != vectors[row].b[i])) return 2;
    }
    if (other[0] != guard || other[5] != guard) return 4;
    if (input[0] != guard || input[37] != guard || output[0] != guard || output[37] != guard) return 4;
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
    parser.add_argument("--isa", choices=("x86_64", "arm64", "riscv64"))
    args = parser.parse_args()
    build = args.build
    cases = list(vectors())
    with tempfile.TemporaryDirectory(prefix="bls-g2-mul-vectors-") as temp:
        directory = Path(temp)
        cfile = directory / "vectors.c"
        for profile, isa, march, stack, triple, member, runner in TARGETS:
            if args.isa is not None and args.isa != isa:
                continue
            cfile.write_text(source(cases).replace("STACK_BYTES", str(stack)))
            platform = profile.removesuffix("-sha")
            archive = "libasm-crypto-sha.a" if profile.endswith("-sha") else "libasm-crypto.a"
            raw = subprocess.check_output(["llvm-ar", "p", build / platform / archive, member])
            obj = directory / "vectors.o"
            obj.write_bytes(globalize(raw, b"crypto_bls_g2_mul"))
            exe = directory / "vectors"
            subprocess.run([
                "clang", "--target=" + triple, *march.split(), "-fuse-ld=lld", "-O2", "-Werror",
                "-ffreestanding", "-fno-builtin", "-nostdlib", "-static", "-Wl,-e,_start",
                "-I" + str(ROOT / "platform" / "linux"),
                str(cfile), str(ROOT / "tests" / "runner" / f"abi_{isa}.s"),
                str(obj), "-o", str(exe),
            ], check=True)
            subprocess.run([*runner, str(exe)], check=True)
            print(f"{profile}: {len(cases)} direct ABI vectors passed", flush=True)


if __name__ == "__main__":
    main()
