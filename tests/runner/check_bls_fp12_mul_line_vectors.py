#!/usr/bin/env python3
"""Run the private Fp12 mul ABI on the five Linux build profiles."""
import argparse
from concurrent.futures import ThreadPoolExecutor
import subprocess
import sys
import tempfile
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
from check_bls_fp_neg_standard_vectors import ROOT, globalize, limbs


TARGETS = (
    ("linux-x86_64", "x86_64", "-march=x86-64", 1712, "x86_64-linux-gnu", "bls12381.o", []),
    ("linux-x86_64-sha", "x86_64", "-march=x86-64", 1712, "x86_64-linux-gnu", "bls12381x.o", []),
    ("linux-arm64", "arm64", "-march=armv8-a", 1744, "aarch64-linux-gnu", "bls12381.o", ["qemu-aarch64", "-cpu", "max"]),
    ("linux-arm64-sha", "arm64", "-march=armv8-a", 1744, "aarch64-linux-gnu", "bls12381.o", ["qemu-aarch64", "-cpu", "max"]),
    ("linux-riscv64", "riscv64", "-march=rv64gc -mabi=lp64d", 1840, "riscv64-linux-gnu", "bls12381.o", ["qemu-riscv64"]),
)


def source(vectors):
    rows = []
    for case in vectors:
        parts = [", ".join(map(limbs, case[i:j])) for i, j in ((0, 12), (12, 18), (18, 30))]
        rows.append("{ {%s}, {%s}, {%s} }" % tuple(parts))
    return r"""
typedef unsigned long long u64;
extern u64 crypto_bls_fp12_mul_line(const u64 *, const u64 *, u64 *);
typedef struct {
  u64 fn, arg[5], paint, status, fault, stack, scratch[4], more[2];
} abi_ctx;
extern void abi_call(abi_ctx *);

void crypto_sha256(void) { __builtin_trap(); }
static const struct { u64 a[72], b[36], want[72]; } vectors[] = {
ROWS
};
static const u64 guard = 0xd9fb83aebbe2237cULL;

static int run(void) {
  for (unsigned row = 0; row < sizeof(vectors) / sizeof(vectors[0]); ++row) {
    u64 input[74], other[38], output[74];
    u64 *a = input + 1, *b = other + 1;
    int same = 1;
    other[0] = other[37] = guard;
    input[0] = input[73] = guard;
    output[0] = output[73] = guard;
    for (unsigned i = 0; i < 72; ++i) {
      a[i] = vectors[row].a[i];
      if (i < 36) {
        b[i] = vectors[row].b[i];
        same &= a[i] == b[i];
      }
      output[i + 1] = ~vectors[row].want[i];
    }
    abi_ctx ctx;
    ctx.fn = (u64)crypto_bls_fp12_mul_line;
    ctx.arg[0] = (u64)a;
    ctx.arg[1] = (u64)(same ? a : b);
    ctx.arg[2] = (u64)(output + 1);
    ctx.arg[3] = ctx.arg[4] = ctx.more[0] = ctx.more[1] = 0;
    ctx.paint = 4096;
    abi_call(&ctx);
    if (ctx.status != 0) return 1;
    if (ctx.fault != 0) return 5;
    if (ctx.stack > STACK_BYTES) return 6;
    for (unsigned i = 0; i < 72; ++i) {
      if (a[i] != vectors[row].a[i] || (i < 36 && b[i] != vectors[row].b[i])) return 2;
      if (output[i + 1] != vectors[row].want[i]) return 3;
    }
    if (other[0] != guard || other[37] != guard) return 4;
    if (input[0] != guard || input[73] != guard || output[0] != guard || output[73] != guard) return 4;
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
    parser.add_argument("--inputs", type=Path)
    args = parser.parse_args()
    build = args.build
    path = args.inputs or build / "verification/bls-fp12-mul-line-inputs.txt"
    cases = [tuple(map(int, line.split())) for line in path.read_text().splitlines()]
    if len(cases) != 100 or any(len(row) != 30 for row in cases) or len({r[:18] for r in cases}) != 100:
        raise ValueError("Unexpected EthLib Fp12 line product cases")

    def check(target):
        profile, isa, march, stack, triple, member, runner = target
        with tempfile.TemporaryDirectory(prefix="bls-fp12-mul-line-vectors-") as temp:
            directory = Path(temp)
            cfile = directory / "vectors.c"
            cfile.write_text(source(cases).replace("STACK_BYTES", str(stack)))
            platform = profile.removesuffix("-sha")
            archive = "libasm-crypto-sha.a" if profile.endswith("-sha") else "libasm-crypto.a"
            raw = subprocess.check_output(["llvm-ar", "p", build / platform / archive, member])
            obj = directory / "vectors.o"
            obj.write_bytes(globalize(raw, b"crypto_bls_fp12_mul_line"))
            exe = directory / "vectors"
            subprocess.run([
                "clang", "--target=" + triple, *march.split(), "-fuse-ld=lld", "-O2", "-Werror",
                "-ffreestanding", "-fno-builtin", "-nostdlib", "-static", "-Wl,-e,_start",
                "-I" + str(ROOT / "platform" / "linux"),
                str(cfile), str(ROOT / "tests" / "runner" / f"abi_{isa}.s"),
                str(obj), "-o", str(exe),
            ], check=True)
            subprocess.run([*runner, str(exe)], check=True)
            return f"{profile}: {len(cases)} direct ABI vectors passed"

    def check_isa(isa):
        return [check(target) for target in TARGETS if target[1] == isa]

    with ThreadPoolExecutor(max_workers=3) as pool:
        for results in pool.map(check_isa, ("x86_64", "arm64", "riscv64")):
            for result in results:
                print(result, flush=True)


if __name__ == "__main__":
    main()
