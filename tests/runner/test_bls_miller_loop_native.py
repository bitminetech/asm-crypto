#!/usr/bin/env python3
"""Run the Miller loop ABI on the five Linux build profiles."""
import argparse
import subprocess
import sys
import tempfile
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
from check_bls_fp_neg_standard_vectors import ROOT, globalize, limbs

sys.path.insert(0, str(ROOT / "tests" / "generator"))
from bls_miller_loop_vectors import vectors

TARGETS = (
    ("linux-x86_64", "x86_64", "-march=x86-64", 2784, "x86_64-linux-gnu", "bls12381.o", []),
    ("linux-x86_64-sha", "x86_64", "-march=x86-64", 2784, "x86_64-linux-gnu", "bls12381x.o", []),
    ("linux-arm64", "arm64", "-march=armv8-a", 2912, "aarch64-linux-gnu", "bls12381.o", ["qemu-aarch64", "-cpu", "max"]),
    ("linux-arm64-sha", "arm64", "-march=armv8-a", 2912, "aarch64-linux-gnu", "bls12381.o", ["qemu-aarch64", "-cpu", "max"]),
    ("linux-riscv64", "riscv64", "-march=rv64gc -mabi=lp64d", 2896, "riscv64-linux-gnu", "bls12381.o", ["qemu-riscv64"]),
)


def source(cases):
    rows = []
    for count, *row in cases:
        rows.append("{" + str(count) + ", " + ", ".join("{" + ", ".join(map(limbs, field)) + "}" for field in row) + "}")
    return r"""
typedef unsigned long long u64;
extern void crypto_bls_miller_loop(u64 *, u64 *, u64, u64 *);
typedef struct {
  u64 fn, arg[5], paint, status, fault, stack, scratch[4], more[2];
} abi_ctx;
extern void abi_call(abi_ctx *);
void crypto_sha256(void) { __builtin_trap(); }
static const struct { u64 count, before[504], after[504], acc[72]; } vectors[] = {
ROWS
};
static const u64 guard = 0xd9fb83aebbe2237cULL;

static int run(void) {
  for (unsigned row = 0; row < sizeof(vectors) / sizeof(vectors[0]); ++row) {
    unsigned n = 72 * vectors[row].count;
    u64 a[506], work[134], out[74];
    a[0] = a[n+1] = work[0] = work[133] = out[0] = out[73] = guard;
    for (unsigned i = 0; i < n; ++i) a[i+1] = vectors[row].before[i];
    for (unsigned i = 0; i < 132; ++i) work[i+1] = guard ^ row ^ i;
    for (unsigned i = 0; i < 72; ++i) out[i+1] = ~guard ^ row ^ i;
    abi_ctx ctx;
    ctx.fn = (u64)crypto_bls_miller_loop;
    ctx.arg[0] = (u64)(out+1);
    ctx.arg[1] = (u64)(a+1);
    ctx.arg[2] = vectors[row].count;
    ctx.arg[3] = (u64)(work+1);
    ctx.arg[4] = ctx.more[0] = ctx.more[1] = 0;
    ctx.paint = 4096;
    abi_call(&ctx);
    if (ctx.fault != 0) return 5;
    if (ctx.stack > STACK_BYTES) return 6;
    for (unsigned i = 0; i < n; ++i) if (a[i+1] != vectors[row].after[i]) return 2;
    for (unsigned i = 0; i < 72; ++i) if (out[i+1] != vectors[row].acc[i]) return 3;
    if (a[0] != guard || a[n+1] != guard || work[0] != guard || work[133] != guard ||
        out[0] != guard || out[73] != guard) return 4;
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
    with tempfile.TemporaryDirectory(prefix="bls-miller-loop-") as temp:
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
            obj.write_bytes(globalize(raw, b"crypto_bls_miller_loop"))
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
