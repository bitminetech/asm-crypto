#!/usr/bin/env python3
"""Run the two Miller step ABIs on the five Linux build profiles."""
import argparse
import subprocess
import sys
import tempfile
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
from check_bls_fp_neg_standard_vectors import ROOT, globalize, limbs

sys.path.insert(0, str(ROOT / "tests" / "generator"))
from bls_miller_vectors import vectors

TARGETS = (
    ("linux-x86_64", "x86_64", "-march=x86-64", (1152, 2720), "x86_64-linux-gnu", "bls12381.o", []),
    ("linux-x86_64-sha", "x86_64", "-march=x86-64", (1152, 2720), "x86_64-linux-gnu", "bls12381x.o", []),
    ("linux-arm64", "arm64", "-march=armv8-a", (1248, 2816), "aarch64-linux-gnu", "bls12381.o", ["qemu-aarch64", "-cpu", "max"]),
    ("linux-arm64-sha", "arm64", "-march=armv8-a", (1248, 2816), "aarch64-linux-gnu", "bls12381.o", ["qemu-aarch64", "-cpu", "max"]),
    ("linux-riscv64", "riscv64", "-march=rv64gc -mabi=lp64d", (1200, 2784), "riscv64-linux-gnu", "bls12381.o", ["qemu-riscv64"]),
)


def source(cases, addition):
    rows = []
    for row in cases:
        rows.append("{" + ", ".join("{" + ", ".join(map(limbs, field)) + "}" for field in row) + "}")
    return r"""
typedef unsigned long long u64;
extern u64 crypto_bls_miller_add(u64 *, const u64 *, const u64 *, u64 *);
extern u64 crypto_bls_miller_double(u64 *, const u64 *, u64 *);
typedef struct {
  u64 fn, arg[5], paint, status, fault, stack, scratch[4], more[2];
} abi_ctx;
extern void abi_call(abi_ctx *);
void crypto_sha256(void) { __builtin_trap(); }
static const struct { u64 t[36], q[24], p[12], point[36], line[36]; } vectors[] = {
ROWS
};
static const u64 guard = 0xd9fb83aebbe2237cULL;

static int run(void) {
  for (unsigned row = 0; row < sizeof(vectors) / sizeof(vectors[0]); ++row) {
    u64 a[38], b[26], c[14], out[38];
    a[0] = a[37] = b[0] = b[25] = c[0] = c[13] = out[0] = out[37] = guard;
    for (unsigned i = 0; i < 36; ++i) {
      a[i+1] = vectors[row].t[i];
      out[i+1] = guard ^ i ^ row;
    }
    for (unsigned i = 0; i < 24; ++i) b[i+1] = vectors[row].q[i];
    for (unsigned i = 0; i < 12; ++i) c[i+1] = vectors[row].p[i];
    abi_ctx ctx;
    ctx.arg[0] = (u64)(a+1);
#if ADDITION
    ctx.fn = (u64)crypto_bls_miller_add;
    ctx.arg[1] = (u64)(b+1);
    ctx.arg[2] = (u64)(c+1);
    ctx.arg[3] = (u64)(out+1);
#else
    ctx.fn = (u64)crypto_bls_miller_double;
    ctx.arg[1] = (u64)(c+1);
    ctx.arg[2] = (u64)(out+1);
    ctx.arg[3] = 0;
#endif
    ctx.arg[4] = ctx.more[0] = ctx.more[1] = 0;
    ctx.paint = 4096;
    abi_call(&ctx);
    if (ctx.status != 0) return 1;
    if (ctx.fault != 0) return 5;
    if (ctx.stack > STACK_BYTES) return 6;
    for (unsigned i = 0; i < 36; ++i) {
      if (out[i+1] != vectors[row].line[i]) return 3;
      if (a[i+1] != vectors[row].point[i]) return 2;
    }
    for (unsigned i = 0; i < 24; ++i) if (b[i+1] != vectors[row].q[i]) return 7;
    for (unsigned i = 0; i < 12; ++i) if (c[i+1] != vectors[row].p[i]) return 8;
    if (a[0] != guard || a[37] != guard || b[0] != guard || b[25] != guard ||
        c[0] != guard || c[13] != guard || out[0] != guard || out[37] != guard) return 4;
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
""".replace("ADDITION", str(int(addition))).replace("ROWS", ",\n".join(rows))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--build", type=Path, default=ROOT / "build")
    parser.add_argument("--isa", choices=("x86_64", "arm64", "riscv64"))
    parser.add_argument("--step", choices=("double", "add"), required=True)
    args = parser.parse_args()
    addition = args.step == "add"
    build = args.build
    cases = list(vectors(addition))
    with tempfile.TemporaryDirectory(prefix="bls-miller-step-") as temp:
        directory = Path(temp)
        cfile = directory / "vectors.c"
        for profile, isa, march, stack, triple, member, runner in TARGETS:
            if args.isa is not None and args.isa != isa:
                continue
            cfile.write_text(source(cases, addition).replace("STACK_BYTES", str(stack[addition])))
            platform = profile.removesuffix("-sha")
            archive = "libasm-crypto-sha.a" if profile.endswith("-sha") else "libasm-crypto.a"
            raw = subprocess.check_output(["llvm-ar", "p", build / platform / archive, member])
            obj = directory / "vectors.o"
            obj.write_bytes(globalize(raw, ("crypto_bls_miller_" + args.step).encode()))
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
