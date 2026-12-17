#!/usr/bin/env python3
"""Run the KZG compute cells ABI on the five Linux build profiles."""
import argparse
from concurrent.futures import ThreadPoolExecutor
import subprocess
import sys
import tempfile
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
from check_bls_fp_neg_standard_vectors import ROOT


TARGETS = (
    ("linux-x86_64", "x86_64", "-march=x86-64", 2416, "x86_64-linux-gnu", []),
    ("linux-x86_64-sha", "x86_64", "-march=x86-64", 2416, "x86_64-linux-gnu", []),
    ("linux-arm64", "arm64", "-march=armv8-a", 2560, "aarch64-linux-gnu", ["qemu-aarch64", "-cpu", "max"]),
    ("linux-arm64-sha", "arm64", "-march=armv8-a", 2560, "aarch64-linux-gnu", ["qemu-aarch64", "-cpu", "max"]),
    ("linux-riscv64", "riscv64", "-march=rv64gc -mabi=lp64d", 2704, "riscv64-linux-gnu", ["qemu-riscv64"]),
)


def source():
    return r"""
typedef unsigned long long u64;
extern u64 crypto_kzg_compute_cells_and_kzg_proofs(const unsigned char *, const unsigned char *,
                                                    unsigned char *, unsigned char *, unsigned char *);
typedef struct {
  u64 fn, arg[5], paint, status, fault, stack, scratch[4], more[2];
} abi_ctx;
extern void abi_call(abi_ctx *);

typedef unsigned char byte;
extern const byte vectors[];
enum { N = 131072, CAP = 2097160 };
enum { SETUP = 1198368, MONOMIAL = 589824, PROOFS = 6144 };
static byte settings[SETUP+32] __attribute__((aligned(16)));
static byte proofs[PROOFS+32] __attribute__((aligned(16)));
static byte blob[N+32] __attribute__((aligned(16)));
static byte cells[2*N+32] __attribute__((aligned(16)));
static byte scratch[CAP+32] __attribute__((aligned(16)));

static int run(void) {
  const byte *v = vectors + MONOMIAL;
  for (unsigned i = 0; i < 28; ++i) {
    u64 capacity = 0;
    for (unsigned j = 0; j < 8; ++j) capacity |= (u64)v[j] << (8*j);
    if (capacity > CAP || capacity < 8) return 8;
    unsigned expected = v[8];
    const byte *input = v+9;
    for (unsigned pad = 0; pad < 2; ++pad) {
      for (unsigned fill = 0; fill < 2; ++fill) {
        const byte poison = fill ? 0xa5 : 0x5a;
        unsigned off = 8 + pad*8;
        for (unsigned j = 0; j < sizeof(settings); ++j)
          settings[j] = j >= off+MONOMIAL && j < off+2*MONOMIAL ? vectors[j-off-MONOMIAL] : poison;
        for (unsigned j = 0; j < sizeof(proofs); ++j) proofs[j] = poison;
        for (unsigned j = 0; j < sizeof(blob); ++j)
          blob[j] = j >= off && j < off+N ? input[j-off] : poison;
        for (unsigned j = 0; j < sizeof(cells); ++j) cells[j] = poison;
        for (unsigned j = 0; j < sizeof(scratch); ++j)
          scratch[j] = j >= off && j < off+8 ? v[j-off] : poison;
        abi_ctx ctx;
        ctx.fn = (u64)crypto_kzg_compute_cells_and_kzg_proofs;
        ctx.arg[0] = (u64)(settings+off);
        ctx.arg[1] = (u64)(blob+off);
        ctx.arg[2] = (u64)(scratch+off);
        ctx.arg[3] = (u64)(cells+off);
        ctx.arg[4] = (u64)(proofs+off);
        ctx.more[0] = ctx.more[1] = 0;
        ctx.paint = 4096;
        abi_call(&ctx);
        for (unsigned j = 0; j < sizeof(settings); ++j)
          if (settings[j] != (j >= off+MONOMIAL && j < off+2*MONOMIAL ? vectors[j-off-MONOMIAL] : poison)) return 6;
        for (unsigned j = 0; j < sizeof(proofs); ++j) {
          int written = !expected && j >= off && j < off+PROOFS;
          if (proofs[j] != (written ? input[3*N+j-off] : poison)) return 7;
        }
        if (ctx.status != expected) return 1;
        if (ctx.fault || !ctx.stack || ctx.stack > STACK_BYTES) return 2;
        for (unsigned j = 0; j < sizeof(blob); ++j)
          if (blob[j] != (j >= off && j < off+N ? input[j-off] : poison)) return 3;
        for (unsigned j = 0; j < sizeof(cells); ++j) {
          int written = !expected && j >= off && j < off+2*N;
          if (cells[j] != (written ? input[N+j-off] : poison)) return 4;
        }
        for (unsigned j = 0; j < sizeof(scratch); ++j) {
          if (expected != 1 && j >= off+8 && j < off+capacity) continue;
          if (scratch[j] != (j >= off && j < off+8 ? v[j-off] : poison)) return 5;
        }
      }
    }
    v = input + N + (expected ? 0 : 2*N + PROOFS);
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
    if len(data) != 589824 + 28 * (9 + 131072) + 8 * (262144 + 6144):
        raise ValueError("wrong EthLib polynomial vector size")

    def check(target):
        profile, isa, march, stack, triple, runner = target
        with tempfile.TemporaryDirectory(prefix="kzg-compute-cells-and-kzg-proofs-vectors-") as temp:
            directory = Path(temp)
            cfile = directory / "vectors.c"
            (directory / "cases.bin").write_bytes(data)
            pack = directory / "cases.s"
            pack.write_text('.section .rodata\n.balign 16\n.global vectors\nvectors:\n.incbin "cases.bin"\n')
            cfile.write_text(source().replace("STACK_BYTES", str(stack)))
            platform = profile.removesuffix("-sha")
            archive = "libasm-crypto-sha.a" if profile.endswith("-sha") else "libasm-crypto.a"
            obj = build / platform / archive
            exe = directory / "vectors"
            subprocess.run([
                "clang", "--target=" + triple, *march.split(), "-fuse-ld=lld", "-O2", "-Werror",
                "-ffreestanding", "-fno-builtin", "-nostdlib", "-static", "-Wl,-e,_start",
                "-I" + str(ROOT / "platform" / "linux"),
                str(cfile), str(pack), str(ROOT / "tests" / "runner" / f"abi_{isa}.s"),
                str(obj), "-o", str(exe),
            ], cwd=directory, check=True)
            subprocess.run([*runner, str(exe)], check=True)
            return f"{profile}: {28 * 2 * 2} direct ABI vectors passed"

    def check_isa(isa):
        return [check(target) for target in TARGETS if target[1] == isa]

    with ThreadPoolExecutor(max_workers=3) as pool:
        for results in pool.map(check_isa, ("x86_64", "arm64", "riscv64")):
            for result in results:
                print(result, flush=True)


if __name__ == "__main__":
    main()
