#!/usr/bin/env python3
"""Run the private mixed G1 addition ABI on the five Linux build profiles."""
import argparse
from concurrent.futures import ThreadPoolExecutor
import subprocess
import sys
import tempfile
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
from check_bls_fp_neg_standard_vectors import ROOT, globalize, limbs


# The x86-64 stack probe starts before CALL pushes the eight-byte return address.
TARGETS = (
    ("linux-x86_64", "x86_64", "-march=x86-64", 1296, "x86_64-linux-gnu", "bls12381.o", []),
    ("linux-x86_64-sha", "x86_64", "-march=x86-64", 1296, "x86_64-linux-gnu", "bls12381x.o", []),
    ("linux-arm64", "arm64", "-march=armv8-a", 1328, "aarch64-linux-gnu", "bls12381.o", ["qemu-aarch64", "-cpu", "max"]),
    ("linux-arm64-sha", "arm64", "-march=armv8-a", 1328, "aarch64-linux-gnu", "bls12381.o", ["qemu-aarch64", "-cpu", "max"]),
    ("linux-riscv64", "riscv64", "-march=rv64gc -mabi=lp64d", 1408, "riscv64-linux-gnu", "bls12381.o", ["qemu-riscv64"]),
)


def source(vectors):
    rows = []
    for row in vectors:
        fields = [", ".join(map(limbs, group)) for group in (row[:3], row[3:5], row[5:])]
        rows.append("{ {" + "}, {".join(fields) + "} }")
    return r"""
typedef unsigned long long u64;
extern u64 crypto_bls_g1_add_affine(const u64 *, const u64 *, u64 *);
typedef struct {
  u64 fn, arg[5], paint, status, fault, stack, scratch[4], more[2];
} abi_ctx;
extern void abi_call(abi_ctx *);

void crypto_sha256(void) { __builtin_trap(); }
static const struct { u64 p[18], q[12], want[18]; } vectors[] = {
ROWS
};
static const u64 guard = 0xd9fb83aebbe2237cULL;

static int run(void) {
  for (unsigned row = 0; row < sizeof(vectors) / sizeof(vectors[0]); ++row) {
    u64 p[20], q[14], output[20];
    p[0] = p[19] = q[0] = q[13] = output[0] = output[19] = guard;
    for (unsigned i = 0; i < 18; ++i) {
      p[i + 1] = vectors[row].p[i];
      output[i + 1] = ~vectors[row].want[i];
    }
    unsigned same = 1;
    for (unsigned i = 0; i < 12; ++i) {
      q[i + 1] = vectors[row].q[i];
      same &= q[i + 1] == p[i + 1];
    }
    abi_ctx ctx;
    ctx.fn = (u64)crypto_bls_g1_add_affine;
    ctx.arg[0] = (u64)(p + 1);
    ctx.arg[1] = (u64)(same ? p + 1 : q + 1);
    ctx.arg[2] = (u64)(output + 1);
    ctx.arg[3] = ctx.arg[4] = ctx.more[0] = ctx.more[1] = 0;
    ctx.paint = 4096;
    abi_call(&ctx);
    if (ctx.status != 0) return 1;
    if (ctx.fault != 0) return 5;
    if (ctx.stack > STACK_BYTES) return 6;
    for (unsigned i = 0; i < 18; ++i) {
      if (p[i + 1] != vectors[row].p[i]) return 2;
      if (output[i + 1] != vectors[row].want[i]) return 3;
    }
    for (unsigned i = 0; i < 12; ++i)
      if (q[i + 1] != vectors[row].q[i]) return 2;
    if (p[0] != guard || p[19] != guard || q[0] != guard || q[13] != guard ||
        output[0] != guard || output[19] != guard) return 4;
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
    path = args.inputs or build / "verification/bls-g1-add-affine-inputs.txt"
    cases = [tuple(map(int, line.split())) for line in path.read_text().splitlines()]
    if (len(cases) != 128 or any(len(row) != 8 for row in cases)
            or len({r[:5] for r in cases}) != 128
            or sum(row[2] == 0 for row in cases) != 32
            or sum(row[7] == 0 for row in cases) != 32):
        raise ValueError("Unexpected EthLib mixed G1 addition cases")

    def check(target):
        profile, isa, march, stack, triple, member, runner = target
        with tempfile.TemporaryDirectory(prefix="bls-g1-add-affine-vectors-") as temp:
            directory = Path(temp)
            cfile = directory / "vectors.c"
            cfile.write_text(source(cases).replace("STACK_BYTES", str(stack)))
            platform = profile.removesuffix("-sha")
            archive = "libasm-crypto-sha.a" if profile.endswith("-sha") else "libasm-crypto.a"
            raw = subprocess.check_output(["llvm-ar", "p", build / platform / archive, member])
            obj = directory / "vectors.o"
            obj.write_bytes(globalize(raw, b"crypto_bls_g1_add_affine"))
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

    def run_isa(isa):
        return [check(target) for target in TARGETS if target[1] == isa]

    with ThreadPoolExecutor(max_workers=3) as pool:
        for group in pool.map(run_isa, ("x86_64", "arm64", "riscv64")):
            print(*group, sep="\n", flush=True)


if __name__ == "__main__":
    main()
