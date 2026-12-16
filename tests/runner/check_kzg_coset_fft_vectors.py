#!/usr/bin/env python3
"""Run the KZG coset FFT ABI on the five Linux build profiles."""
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
    ("linux-x86_64", "x86_64", "-march=x86-64", 272, "x86_64-linux-gnu", []),
    ("linux-x86_64-sha", "x86_64", "-march=x86-64", 272, "x86_64-linux-gnu", []),
    ("linux-arm64", "arm64", "-march=armv8-a", 256, "aarch64-linux-gnu", ["qemu-aarch64", "-cpu", "max"]),
    ("linux-arm64-sha", "arm64", "-march=armv8-a", 256, "aarch64-linux-gnu", ["qemu-aarch64", "-cpu", "max"]),
    ("linux-riscv64", "riscv64", "-march=rv64gc -mabi=lp64d", 368, "riscv64-linux-gnu", ["qemu-riscv64"]),
)


def source():
    return r"""
typedef unsigned long long u64;
extern u64 crypto_kzg_coset_fft(unsigned char *, const u64 *, const unsigned char *, const u64 *);
typedef struct {
  u64 fn, arg[5], paint, status, fault, stack, scratch[4], more[2];
} abi_ctx;
extern void abi_call(abi_ctx *);

typedef unsigned char byte;
extern const byte vectors[];
static byte state[8192*32+32] __attribute__((aligned(16)));
static byte roots[8192*32+32] __attribute__((aligned(16)));

static int run(void) {
  const byte *v = vectors;
  for (unsigned i = 0; i < 18; ++i) {
    const u64 *n = (const u64 *)v;
    const u64 *direction = (const u64 *)(v+8);
    if (*n > 8192 || *n < 2 || *direction != (i&1)) return 8;
    unsigned size = *n * 32;
    v += 16;
    for (unsigned pad = 0; pad < 2; ++pad) {
      for (unsigned fill = 0; fill < 2; ++fill) {
        const byte poison = fill ? 0xa5 : 0x5a;
        unsigned off = 8 + pad*8;
        for (unsigned j = 0; j < sizeof(state); ++j) {
          int active = j >= off && j < off+size;
          state[j] = active ? v[j-off] : poison;
          roots[j] = active ? v[size+j-off] : poison;
        }
        abi_ctx ctx;
        ctx.fn = (u64)crypto_kzg_coset_fft;
        ctx.arg[0] = (u64)(state+off);
        ctx.arg[1] = (u64)n;
        ctx.arg[2] = (u64)(roots+off);
        ctx.arg[3] = (u64)direction;
        ctx.arg[4] = 0;
        ctx.more[0] = ctx.more[1] = 0;
        ctx.paint = 4096;
        abi_call(&ctx);
        if (ctx.status != 0) return 1;
        if (ctx.fault || !ctx.stack || ctx.stack > STACK_BYTES) return 2;
        for (unsigned j = 0; j < sizeof(state); ++j) {
          int active = j >= off && j < off+size;
          if (roots[j] != (active ? v[size+j-off] : poison)) return 3;
          if (state[j] != (active ? v[2*size+j-off] : poison)) return 4;
        }
      }
    }
    v += 3*size;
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
    cursor = 0
    for n in (2, 4, 8, 16, 32, 64, 128, 4096, 8192):
        for direction in (0, 1):
            header = n.to_bytes(8, "little") + direction.to_bytes(8, "little")
            if data[cursor:cursor + 16] != header:
                raise ValueError("wrong EthLib FFT case header")
            cursor += 16 + 3 * n * 32
    if len(data) != cursor:
        raise ValueError("wrong EthLib FFT vector size")

    def check(target):
        profile, isa, march, stack, triple, runner = target
        with tempfile.TemporaryDirectory(prefix="kzg-coset-fft-vectors-") as temp:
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
            globalize_elf_symbol(local, "crypto_kzg_coset_fft")
            exe = directory / "vectors"
            subprocess.run([
                "clang", "--target=" + triple, *march.split(), "-fuse-ld=lld", "-O2", "-Werror",
                "-ffreestanding", "-fno-builtin", "-nostdlib", "-static", "-Wl,-e,_start",
                "-I" + str(ROOT / "platform" / "linux"),
                str(cfile), str(pack), str(ROOT / "tests" / "runner" / f"abi_{isa}.s"),
                str(local), str(obj), "-o", str(exe),
            ], cwd=directory, check=True)
            subprocess.run([*runner, str(exe)], check=True)
            return f"{profile}: {18 * 2 * 2} direct ABI vectors passed"

    def check_isa(isa):
        return [check(target) for target in TARGETS if target[1] == isa]

    with ThreadPoolExecutor(max_workers=3) as pool:
        for results in pool.map(check_isa, ("x86_64", "arm64", "riscv64")):
            for result in results:
                print(result, flush=True)


if __name__ == "__main__":
    main()
