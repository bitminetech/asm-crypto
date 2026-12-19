#!/usr/bin/env python3
"""Run the shared four-pointer Montgomery and modular ABIs on the five Linux build profiles."""
import argparse
from concurrent.futures import ThreadPoolExecutor
import subprocess
import sys
import tempfile
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
from check_bls_fp_neg_standard_vectors import ROOT, globalize


TARGETS = (
    ("linux-x86_64", "x86_64", "-march=x86-64", 216, "x86_64-linux-gnu", "secp256k1.o", []),
    ("linux-x86_64-sha", "x86_64", "-march=x86-64", 216, "x86_64-linux-gnu", "secp256k1.o", []),
    ("linux-arm64", "arm64", "-march=armv8-a", 192, "aarch64-linux-gnu", "secp256k1.o", ["qemu-aarch64", "-cpu", "max"]),
    ("linux-arm64-sha", "arm64", "-march=armv8-a", 192, "aarch64-linux-gnu", "secp256k1.o", ["qemu-aarch64", "-cpu", "max"]),
    ("linux-riscv64", "riscv64", "-march=rv64gc -mabi=lp64d", 240, "riscv64-linux-gnu", "secp256k1.o", ["qemu-riscv64"]),
)


def cases(curve="secp256k1", operation="pow"):
    moduli = {"p256": (2**256 - 2**224 + 2**192 + 2**96 - 1,
                       0xffffffff00000000ffffffffffffffffbce6faada7179e84f3b9cac2fc632551),
              "secp256k1": (2**256 - 2**32 - 977,
                            0xfffffffffffffffffffffffffffffffebaaedce6af48a03bbfd25e8cd0364141)}
    for m in moduli[curve]:
        record = [m, -pow(m, -1, 2**64) % 2**64, 2**256 % m, 2**512 % m]
        edges = [0, 1, 2**64 - 1, 2**64, 2**128 - 1, 2**192, m // 2, m // 2 + 1, m - 2, m - 1]
        for a in edges:
            if operation == "pow":
                for b in (0, 1, 2, 2**64 - 1, 2**64, 2**128, 2**192, 2**255, m - 2, 2**256 - 1):
                    yield a, b, record, pow(a * pow(2**256, -1, m), b, m) * 2**256 % m
            else:
                for b in edges:
                    value = {"add": a + b, "sub": a - b, "mul": a * b * pow(2**256, -1, m)}[operation]
                    yield a, b, record, value % m


def source(vectors):
    def words(n, size=4):
        return ", ".join(f"0x{(n >> (64*i)) & (2**64-1):016x}ULL" for i in range(size))

    rows = []
    for a, b, (m, inv, one, r2), want in vectors:
        mod = ", ".join((words(m), words(inv, 1), words(one), words(r2)))
        rows.append("{ {%s}, {%s}, {%s}, {%s} }" % (words(a), words(b), mod, words(want)))
    return r"""
typedef unsigned long long u64;
extern u64 crypto_secp256k1_mod_pow(const u64 *, const u64 *, const u64 *, u64 *);
typedef struct {
  u64 fn, arg[5], paint, status, fault, stack, scratch[4], more[2];
} abi_ctx;
extern void abi_call(abi_ctx *);

void crypto_hmac_sha256(void) { __builtin_trap(); }
static const struct { u64 a[4], b[4], m[13], want[4]; } vectors[] = {
ROWS
};
static const u64 guard = 0xd9fb83aebbe2237cULL;

static int run(void) {
  for (unsigned row = 0; row < sizeof(vectors) / sizeof(vectors[0]); ++row) {
    u64 a[4], b[4], m[13], output[6];
    output[0] = output[5] = guard;
    for (unsigned i = 0; i < 4; ++i) {
      a[i] = vectors[row].a[i];
      b[i] = vectors[row].b[i];
      output[i + 1] = ~vectors[row].want[i];
    }
    for (unsigned i = 0; i < 13; ++i) m[i] = vectors[row].m[i];
    abi_ctx ctx;
    ctx.fn = (u64)crypto_secp256k1_mod_pow;
    ctx.arg[0] = (u64)a;
    ctx.arg[1] = (u64)(a[0] == b[0] && a[1] == b[1] && a[2] == b[2] && a[3] == b[3] ? a : b);
    ctx.arg[2] = (u64)m;
    ctx.arg[3] = (u64)(output + 1);
    ctx.arg[4] = ctx.more[0] = ctx.more[1] = 0;
    ctx.paint = 4096;
    abi_call(&ctx);
    if (ctx.status != 0) return 1;
    if (ctx.fault != 0) return 5;
    if (ctx.stack > STACK_BYTES) return 6;
    for (unsigned i = 0; i < 4; ++i) {
      if (a[i] != vectors[row].a[i] || b[i] != vectors[row].b[i]) return 2;
      if (output[i + 1] != vectors[row].want[i]) return 3;
    }
    for (unsigned i = 0; i < 13; ++i) if (m[i] != vectors[row].m[i]) return 7;
    if (output[0] != guard || output[5] != guard) return 4;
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
    parser.add_argument("--curve", choices=("secp256k1", "p256"), default="secp256k1")
    parser.add_argument("--operation", choices=("pow", "add", "sub", "mul"), default="pow")
    parser.add_argument("--reference-input", type=Path)
    args = parser.parse_args()
    build, curve = args.build, args.curve
    vectors = list(cases(curve, args.operation))
    symbol = f"crypto_{curve}_mod_{args.operation}"
    if args.reference_input:
        args.reference_input.write_bytes(b"".join(x.to_bytes(32, "little")
                                                  for a, b, (m, *_), c in vectors for x in (m, a, b, c)))

    def check(target):
        profile, isa, march, stack, triple, member, runner = target
        if args.operation != "pow":
            stack = ({"x86_64": 56, "arm64": 0, "riscv64": 32}[isa] if args.operation == "mul"
                     else 8 if isa == "x86_64" else 0)
        with tempfile.TemporaryDirectory(prefix=symbol + "-vectors-") as temp:
            directory = Path(temp)
            cfile = directory / "vectors.c"
            cfile.write_text(source(vectors).replace("STACK_BYTES", str(stack)).replace("crypto_secp256k1_mod_pow", symbol))
            platform = profile.removesuffix("-sha")
            archive = "libasm-crypto-sha.a" if profile.endswith("-sha") else "libasm-crypto.a"
            raw = subprocess.check_output(["llvm-ar", "p", build / platform / archive, member.replace("secp256k1", curve)])
            obj = directory / "vectors.o"
            obj.write_bytes(globalize(raw, symbol.encode()))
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
