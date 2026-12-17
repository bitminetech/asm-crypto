#!/usr/bin/env python3
"""Run the KZG proof implementation ABI on the five Linux build profiles."""
import argparse
from concurrent.futures import ThreadPoolExecutor
import subprocess
import sys
import tempfile
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
from check_bls_fp_neg_standard_vectors import ROOT
from test_bls_fp_canonical_standard_native import globalize_elf_symbol


TARGETS = (
    ("linux-x86_64", "x86_64", "-march=x86-64", 1552, "x86_64-linux-gnu", []),
    ("linux-x86_64-sha", "x86_64", "-march=x86-64", 1552, "x86_64-linux-gnu", []),
    ("linux-arm64", "arm64", "-march=armv8-a", 1616, "aarch64-linux-gnu", ["qemu-aarch64", "-cpu", "max"]),
    ("linux-arm64-sha", "arm64", "-march=armv8-a", 1616, "aarch64-linux-gnu", ["qemu-aarch64", "-cpu", "max"]),
    ("linux-riscv64", "riscv64", "-march=rv64gc -mabi=lp64d", 1728, "riscv64-linux-gnu", ["qemu-riscv64"]),
)


def source():
    return r"""
typedef unsigned long long u64;
extern void crypto_kzg_proof_impl(const unsigned char *, const unsigned char *, const unsigned char *,
                                  unsigned char *, unsigned char *, unsigned char *);
typedef struct {
  u64 fn, arg[5], paint, status, fault, stack, scratch[4], more[2];
} abi_ctx;
extern void abi_call(abi_ctx *);

typedef unsigned char byte;
extern const byte vectors[];
enum { SETTINGS = 1198368, LAGRANGE = 589824, N = 131072, WORK = 1310720 };
#define BUFFER(name, n) static byte name[(n)+32] __attribute__((aligned(16)))
BUFFER(setup, SETTINGS);
BUFFER(poly, N);
BUFFER(point, 32);
BUFFER(work, WORK);
BUFFER(proof, 144);
BUFFER(y, 32);

static int run(void) {
  const byte *v = vectors + LAGRANGE;
  for (unsigned i = 0; i < 6; ++i, v += N+208) {
    for (unsigned pad = 0; pad < 2; ++pad) {
      for (unsigned fill = 0; fill < 2; ++fill) {
        const byte poison = fill ? 0xa5 : 0x5a;
        unsigned off = 8 + pad*8;
        for (unsigned j = 0; j < sizeof(setup); ++j)
          setup[j] = j >= off && j < off+LAGRANGE ? vectors[j-off] : poison;
        for (unsigned j = 0; j < sizeof(poly); ++j)
          poly[j] = j >= off && j < off+N ? v[j-off] : poison;
        for (unsigned j = 0; j < sizeof(point); ++j)
          point[j] = j >= off && j < off+32 ? v[N+j-off] : poison;
        for (unsigned j = 0; j < sizeof(proof); ++j) proof[j] = poison;
        for (unsigned j = 0; j < sizeof(y); ++j) y[j] = poison;
        for (unsigned j = 0; j < sizeof(work); ++j) work[j] = poison;
        abi_ctx ctx;
        ctx.fn = (u64)crypto_kzg_proof_impl;
        ctx.arg[0] = (u64)(setup+off);
        ctx.arg[1] = (u64)(poly+off);
        ctx.arg[2] = (u64)(point+off);
        ctx.arg[3] = (u64)(work+off);
        ctx.arg[4] = (u64)(proof+off);
        ctx.more[0] = (u64)(y+off);
        ctx.more[1] = 0;
        ctx.paint = 4096;
        abi_call(&ctx);
        if (ctx.fault || !ctx.stack || ctx.stack > STACK_BYTES) return 1;
        for (unsigned j = 0; j < sizeof(setup); ++j)
          if (setup[j] != (j >= off && j < off+LAGRANGE ? vectors[j-off] : poison)) return 2;
        for (unsigned j = 0; j < sizeof(poly); ++j)
          if (poly[j] != (j >= off && j < off+N ? v[j-off] : poison)) return 3;
        for (unsigned j = 0; j < sizeof(point); ++j)
          if (point[j] != (j >= off && j < off+32 ? v[N+j-off] : poison)) return 4;
        for (unsigned j = 0; j < sizeof(y); ++j)
          if (y[j] != (j >= off && j < off+32 ? v[N+32+j-off] : poison)) return 5;
        for (unsigned j = 0; j < sizeof(proof); ++j)
          if (proof[j] != (j >= off && j < off+144 ? v[N+64+j-off] : poison)) return 6;
        for (unsigned j = 0; j < sizeof(work); ++j)
          if ((j < off || j >= off+WORK) && work[j] != poison) return 7;
      }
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
"""


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--build", type=Path, default=ROOT / "build")
    parser.add_argument("--reference-input", required=True, type=Path)
    args = parser.parse_args()
    build = args.build.resolve()
    data = args.reference_input.read_bytes()
    if len(data) != 589824 + 6 * (131072 + 208):
        raise ValueError("wrong EthLib proof vector size")

    def check(target):
        profile, isa, march, stack, triple, runner = target
        with tempfile.TemporaryDirectory(prefix="kzg-proof-impl-vectors-") as temp:
            directory = Path(temp)
            cfile = directory / "vectors.c"
            (directory / "cases.bin").write_bytes(data)
            pack = directory / "cases.s"
            pack.write_text('.section .rodata\n.balign 16\n.global vectors\nvectors:\n.incbin "cases.bin"\n')
            cfile.write_text(source().replace("STACK_BYTES", str(stack)))
            platform = profile.removesuffix("-sha")
            archive = "libasm-crypto-sha.a" if profile.endswith("-sha") else "libasm-crypto.a"
            obj = build / platform / archive
            member = "bls12381x.o" if isa == "x86_64" and profile.endswith("-sha") else "bls12381.o"
            local = directory / "private.o"
            local.write_bytes(subprocess.check_output(["llvm-ar", "p", obj, member]))
            globalize_elf_symbol(local, "crypto_kzg_proof_impl")
            exe = directory / "vectors"
            subprocess.run([
                "clang", "--target=" + triple, *march.split(), "-fuse-ld=lld", "-O2", "-Werror",
                "-ffreestanding", "-fno-builtin", "-nostdlib", "-static", "-Wl,-e,_start",
                "-I" + str(ROOT / "platform" / "linux"),
                str(cfile), str(pack), str(ROOT / "tests" / "runner" / f"abi_{isa}.s"),
                str(local), str(obj), "-o", str(exe),
            ], cwd=directory, check=True)
            subprocess.run([*runner, str(exe)], check=True)
            return f"{profile}: {6 * 2 * 2} direct ABI vectors passed"

    def check_isa(isa):
        return [check(target) for target in TARGETS if target[1] == isa]

    with ThreadPoolExecutor(max_workers=3) as pool:
        for results in pool.map(check_isa, ("x86_64", "arm64", "riscv64")):
            for result in results:
                print(result, flush=True)


if __name__ == "__main__":
    main()
