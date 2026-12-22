#!/usr/bin/env python3
"""Run the private p256 projective scalar multiplication ABI on the five Linux build profiles."""
import argparse
from concurrent.futures import ThreadPoolExecutor
import subprocess
import sys
import tempfile
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
from check_bls_fp_neg_standard_vectors import ROOT, globalize


TARGETS = (
    ("linux-x86_64", "x86_64", "-march=x86-64", 920, "x86_64-linux-gnu", "p256.o", []),
    ("linux-x86_64-sha", "x86_64", "-march=x86-64", 920, "x86_64-linux-gnu", "p256.o", []),
    ("linux-arm64", "arm64", "-march=armv8-a", 928, "aarch64-linux-gnu", "p256.o", ["qemu-aarch64", "-cpu", "max"]),
    ("linux-arm64-sha", "arm64", "-march=armv8-a", 928, "aarch64-linux-gnu", "p256.o", ["qemu-aarch64", "-cpu", "max"]),
    ("linux-riscv64", "riscv64", "-march=rv64gc -mabi=lp64d", 992, "riscv64-linux-gnu", "p256.o", ["qemu-riscv64"]),
)


def cases(path):
    for line in path.read_text().splitlines():
        row = bytes(map(int, line.split()))
        if len(row) != 224:
            raise ValueError("wrong P-256 point multiplication record width")
        limbs = tuple(int.from_bytes(row[i:i + 32], "little") for i in range(0, 224, 32))
        yield limbs[:3], limbs[3:4], limbs[4:]


def source(vectors):
    def words(n, size=4):
        return ", ".join(f"0x{(n >> (64*i)) & (2**64-1):016x}ULL" for i in range(size))

    rows = []
    for first, second, result in vectors:
        rows.append("{ " + ", ".join("{ " + ", ".join(map(words, t)) + " }"
                                     for t in (first, second, result)) + " }")
    return r"""
typedef unsigned long long u64;
extern u64 crypto_p256_point_mul(const u64 *, const u64 *, u64 *);
typedef struct {
  u64 fn, arg[5], paint, status, fault, stack, scratch[4], more[2];
} abi_ctx;
extern void abi_call(abi_ctx *);

void crypto_hmac_sha256(void) { __builtin_trap(); }
static const struct { u64 point[12], scalar[4], want[12]; } vectors[] = {
ROWS
};
static const u64 guard = 0xd9fb83aebbe2237cULL;

static int run(void) {
  for (unsigned row = 0; row < sizeof(vectors) / sizeof(vectors[0]); ++row) {
    u64 point[12], scalar[4], output[14];
    output[0] = output[13] = guard;
    for (unsigned i = 0; i < 12; ++i) point[i] = vectors[row].point[i];
    for (unsigned i = 0; i < 12; ++i) output[i + 1] = ~vectors[row].want[i];
    for (unsigned i = 0; i < 4; ++i) scalar[i] = vectors[row].scalar[i];
    abi_ctx ctx;
    ctx.fn = (u64)crypto_p256_point_mul;
    ctx.arg[0] = (u64)point;
    ctx.arg[1] = (u64)scalar;
    ctx.arg[2] = (u64)(output + 1);
    ctx.arg[3] = 0;
    ctx.arg[4] = ctx.more[0] = ctx.more[1] = 0;
    ctx.paint = 4096;
    abi_call(&ctx);
    if (ctx.status != 0) return 1;
    if (ctx.fault != 0) return 5;
    if (ctx.stack > STACK_BYTES) return 6;
    for (unsigned i = 0; i < 12; ++i) if (point[i] != vectors[row].point[i]) return 2;
    for (unsigned i = 0; i < 4; ++i) if (scalar[i] != vectors[row].scalar[i]) return 7;
    for (unsigned i = 0; i < 12; ++i) if (output[i + 1] != vectors[row].want[i]) return 3;
    if (output[0] != guard || output[13] != guard) return 4;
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
    build = parser.parse_args().build
    vectors = list(cases(build / "verification/p256-point-mul-inputs.txt"))
    if len(vectors) != 32:
        raise ValueError("incomplete P-256 scalar multiplication records")

    def check(target):
        profile, isa, march, stack, triple, member, runner = target
        with tempfile.TemporaryDirectory(prefix="p256-point-mul-vectors-") as temp:
            directory = Path(temp)
            cfile = directory / "vectors.c"
            cfile.write_text(source(vectors).replace("STACK_BYTES", str(stack)))
            platform = profile.removesuffix("-sha")
            archive = "libasm-crypto-sha.a" if profile.endswith("-sha") else "libasm-crypto.a"
            raw = subprocess.check_output(["llvm-ar", "p", build / platform / archive, member])
            obj = directory / "vectors.o"
            obj.write_bytes(globalize(raw, b"crypto_p256_point_mul"))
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
