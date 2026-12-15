#!/usr/bin/env python3
"""Run the P-256 ECDH ABI on the five Linux build profiles."""
import argparse
from concurrent.futures import ThreadPoolExecutor
import subprocess
import sys
import tempfile
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
from check_bls_fp_neg_standard_vectors import ROOT


# abi_call paints before CALL, including its 8-byte return slot on x86-64.
TARGETS = (
    ("linux-x86_64", "x86_64", "-march=x86-64", 1264 + 8, "x86_64-linux-gnu", "p256.o", []),
    ("linux-x86_64-sha", "x86_64", "-march=x86-64", 1264 + 8, "x86_64-linux-gnu", "p256.o", []),
    ("linux-arm64", "arm64", "-march=armv8-a", 1312, "aarch64-linux-gnu", "p256.o", ["qemu-aarch64", "-cpu", "max"]),
    ("linux-arm64-sha", "arm64", "-march=armv8-a", 1312, "aarch64-linux-gnu", "p256.o", ["qemu-aarch64", "-cpu", "max"]),
    ("linux-riscv64", "riscv64", "-march=rv64gc -mabi=lp64d", 1392, "riscv64-linux-gnu", "p256.o", ["qemu-riscv64"]),
)


def source(vectors):
    rows = []
    for vector in vectors:
        rows.append("{ {%s}, %d, {%s} }" % (
            ", ".join(map(str, vector[:97])), vector[97], ", ".join(map(str, vector[98:]))))
    return r"""
typedef unsigned long long u64;
extern u64 crypto_p256_ecdh(const unsigned char *, const unsigned char *, unsigned char *);
typedef struct {
  u64 fn, arg[5], paint, status, fault, stack, scratch[4], more[2];
} abi_ctx;
extern void abi_call(abi_ctx *);

void crypto_hmac_sha256(void) { __builtin_trap(); }
static const struct { unsigned char a[97], status, want[32]; } vectors[] = {
ROWS
};
static const u64 guard = 0xd9fb83aebbe2237cULL;

static int run(void) {
  for (unsigned row = 0; row < sizeof(vectors) / sizeof(vectors[0]); ++row) {
    _Alignas(16) unsigned char input[81], secret[48], output[48];
    unsigned char *a = input + 8;
    for (unsigned i = 0; i < 8; ++i) {
      input[i] = input[73 + i] = output[i] = output[40 + i] = secret[i] = secret[40 + i] = (unsigned char)(guard >> (8*i));
    }
    for (unsigned i = 0; i < 65; ++i) a[i] = vectors[row].a[i];
    for (unsigned i = 0; i < 32; ++i) secret[i + 8] = vectors[row].a[65 + i];
    for (unsigned i = 0; i < 32; ++i) output[i + 8] = ~vectors[row].want[i];
    abi_ctx ctx;
    ctx.fn = (u64)crypto_p256_ecdh;
    ctx.arg[0] = (u64)a;
    ctx.arg[1] = (u64)(secret + 8);
    ctx.arg[2] = (u64)(output + 8);
    ctx.arg[3] = ctx.arg[4] = ctx.more[0] = ctx.more[1] = 0;
    ctx.paint = 4096;
    abi_call(&ctx);
    if (ctx.status != vectors[row].status) return 1;
    if (ctx.fault != 0) return 5;
    if (ctx.stack > STACK_BYTES) return 6;
    for (unsigned i = 0; i < 65; ++i) if (a[i] != vectors[row].a[i]) return 2;
    for (unsigned i = 0; i < 32; ++i) {
      if (secret[i + 8] != vectors[row].a[65 + i]) return 2;
      unsigned char expected = vectors[row].want[i];
      if (ctx.status) expected = ~expected;
      if (output[i + 8] != expected) return 3;
    }
    for (unsigned i = 0; i < 8; ++i) {
      unsigned char pattern = (unsigned char)(guard >> (8*i));
      if (input[i] != pattern || input[i + 73] != pattern ||
          output[i] != pattern || output[i + 40] != pattern ||
          secret[i] != pattern || secret[i + 40] != pattern) return 4;
    }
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
    path = args.inputs or build / "verification/p256-ecdh-inputs.txt"
    cases = [tuple(map(int, line.split())) for line in path.read_text().splitlines()]
    if (len(cases) != 380 or any(len(row) != 130 or any(x not in range(256) for x in row) for row in cases)
            or {row[97] for row in cases} != {0, 4, 5} or len({r[:97] for r in cases}) != 380):
        raise ValueError("Unexpected SEC 1 cases")

    def check(target):
        profile, isa, march, stack, triple, member, runner = target
        with tempfile.TemporaryDirectory(prefix="p256-ecdh-vectors-") as temp:
            directory = Path(temp)
            cfile = directory / "vectors.c"
            cfile.write_text(source(cases).replace("STACK_BYTES", str(stack)))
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
            return f"{profile}: {len(cases)} direct ABI vectors passed"

    with ThreadPoolExecutor(max_workers=3) as pool:
        for result in pool.map(check, TARGETS):
            print(result, flush=True)


if __name__ == "__main__":
    main()
