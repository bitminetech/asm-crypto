#!/usr/bin/env python3
"""Run the private simple SWU ABI on the five Linux build profiles."""
import argparse
from concurrent.futures import ThreadPoolExecutor
import subprocess
import sys
import tempfile
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
from check_bls_fp_neg_standard_vectors import ROOT, globalize, limbs


TARGETS = (
    ("linux-x86_64", "x86_64", "-march=x86-64", 2208, "x86_64-linux-gnu", "bls12381.o", []),
    ("linux-x86_64-sha", "x86_64", "-march=x86-64", 2208, "x86_64-linux-gnu", "bls12381x.o", []),
    ("linux-arm64", "arm64", "-march=armv8-a", 2304, "aarch64-linux-gnu", "bls12381.o", ["qemu-aarch64", "-cpu", "max"]),
    ("linux-arm64-sha", "arm64", "-march=armv8-a", 2304, "aarch64-linux-gnu", "bls12381.o", ["qemu-aarch64", "-cpu", "max"]),
    ("linux-riscv64", "riscv64", "-march=rv64gc -mabi=lp64d", 2416, "riscv64-linux-gnu", "bls12381.o", ["qemu-riscv64"]),
)


P = int("1a0111ea397fe69a4b1ba7b6434bacd764774b84f38512bf6730d2a0f6b0f6241eabfffeb153ffffb9feffffffffaaab", 16)


def add(a, b):
    return (a[0] + b[0]) % P, (a[1] + b[1]) % P


def mul(a, b):
    return (a[0]*b[0] - a[1]*b[1]) % P, (a[0]*b[1] + a[1]*b[0]) % P


def inverse(a):
    factor = pow((a[0]**2 + a[1]**2) % P, P-2, P)
    return a[0]*factor % P, -a[1]*factor % P


def root(a):
    x, y = a
    if not y:
        c = pow(x, (P+1)//4, P)
        return (c, 0) if c*c % P == x else (0, c)
    norm = (x*x + y*y) % P
    s = pow(norm, (P+1)//4, P)
    if s*s % P != norm:
        return None
    u = (x+s)*((P+1)//2) % P
    c = pow(u, (P+1)//4, P)
    d = y*pow(2*c, P-2, P) % P
    return (c, d) if c*c % P == u else (d, c)


def simple_swu(u):
    a, b, z = (0, 240), (1012, 1012), (-2, -1)
    zu2 = mul(z, mul(u, u))
    denom = add(mul(zu2, zu2), zu2)
    if denom == (0, 0):
        x1 = mul(b, inverse(mul(z, a)))
    else:
        x1 = mul(mul((-1012, -1012), inverse(a)), add((1, 0), inverse(denom)))
    for x in (x1, mul(zu2, x1)):
        g = add(mul(add(mul(x, x), a), x), b)
        y = root(g)
        if y is not None:
            if ((y[0] or y[1]) ^ (u[0] or u[1])) & 1:
                y = (-y[0] % P, -y[1] % P)
            if mul(y, y) != g:
                raise ValueError("invalid test point")
            return (*x, *y)
    raise ValueError("neither candidate has a root")


def vectors():
    from random import Random
    rng = Random(9380)
    edges = (0, 1, 2, P//2, P-2, P-1)
    inputs = [(a, b) for a in edges for b in edges]
    inputs.extend((rng.randrange(P), rng.randrange(P)) for _ in range(64))
    for u in inputs:
        yield tuple((v << 384) % P for v in (*u, *simple_swu(u)))


def source(vectors):
    rows = []
    for x, y, a, b, c, d in vectors:
        rows.append("{ {%s, %s}, {%s, %s, %s, %s} }" % tuple(map(limbs, (x, y, a, b, c, d))))
    return r"""
typedef unsigned long long u64;
extern u64 crypto_bls_simple_swu(u64 *, const u64 *);
typedef struct {
  u64 fn, arg[5], paint, status, fault, stack, scratch[4], more[2];
} abi_ctx;
extern void abi_call(abi_ctx *);

void crypto_sha256(void) { __builtin_trap(); }
static const struct { u64 a[12], want[24]; } vectors[] = {
ROWS
};
static const u64 guard = 0xd9fb83aebbe2237cULL;

static int run(void) {
  for (unsigned row = 0; row < sizeof(vectors) / sizeof(vectors[0]); ++row) {
    u64 input[14], output[26];
    u64 *a = input + 1;
    input[0] = input[13] = guard;
    output[0] = output[25] = guard;
    for (unsigned i = 0; i < 12; ++i) {
      a[i] = vectors[row].a[i];
    }
    for (unsigned i = 0; i < 24; ++i) {
      output[i + 1] = ~vectors[row].want[i];
    }
    abi_ctx ctx;
    ctx.fn = (u64)crypto_bls_simple_swu;
    ctx.arg[1] = (u64)a;
    ctx.arg[0] = (u64)(output + 1);
    ctx.arg[2] = ctx.arg[3] = ctx.arg[4] = ctx.more[0] = ctx.more[1] = 0;
    ctx.paint = 4096;
    abi_call(&ctx);
    if (ctx.status != 0) return 1;
    if (ctx.fault != 0) return 5;
    if (ctx.stack > STACK_BYTES) return 6;
    for (unsigned i = 0; i < 12; ++i) {
      if (a[i] != vectors[row].a[i]) return 2;
    }
    for (unsigned i = 0; i < 24; ++i) {
      if (output[i + 1] != vectors[row].want[i]) return 3;
    }
    if (input[0] != guard || input[13] != guard || output[0] != guard || output[25] != guard) return 4;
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
    cases = list(vectors())

    def check(target):
        profile, isa, march, stack, triple, member, runner = target
        with tempfile.TemporaryDirectory(prefix="bls-simple-swu-vectors-") as temp:
            directory = Path(temp)
            cfile = directory / "vectors.c"
            cfile.write_text(source(cases).replace("STACK_BYTES", str(stack)))
            platform = profile.removesuffix("-sha")
            archive = "libasm-crypto-sha.a" if profile.endswith("-sha") else "libasm-crypto.a"
            raw = subprocess.check_output(["llvm-ar", "p", build / platform / archive, member])
            obj = directory / "vectors.o"
            obj.write_bytes(globalize(raw, b"crypto_bls_simple_swu"))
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
        for group in pool.map(check_isa, ("x86_64", "arm64", "riscv64")):
            for result in group:
                print(result, flush=True)


if __name__ == "__main__":
    main()
