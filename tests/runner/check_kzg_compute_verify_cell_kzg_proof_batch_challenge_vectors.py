#!/usr/bin/env python3
"""Run the KZG cell batch challenge ABI on the five Linux build profiles."""
import argparse
from concurrent.futures import ThreadPoolExecutor
import subprocess
import sys
import tempfile
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
from check_bls_fp_neg_standard_vectors import ROOT


TARGETS = (
    ("linux-x86_64", "x86_64", "-march=x86-64", 2656, "x86_64-linux-gnu", []),
    ("linux-x86_64-sha", "x86_64", "-march=x86-64", 2656, "x86_64-linux-gnu", []),
    ("linux-arm64", "arm64", "-march=armv8-a", 2832, "aarch64-linux-gnu", ["qemu-aarch64", "-cpu", "max"]),
    ("linux-arm64-sha", "arm64", "-march=armv8-a", 2832, "aarch64-linux-gnu", ["qemu-aarch64", "-cpu", "max"]),
    ("linux-riscv64", "riscv64", "-march=rv64gc -mabi=lp64d", 2992, "riscv64-linux-gnu", ["qemu-riscv64"]),
)


def source():
    return r"""
typedef unsigned long long u64;
extern u64 crypto_kzg_compute_verify_cell_kzg_proof_batch_challenge(const unsigned char *, const unsigned char *, const unsigned char *, const unsigned char *, const unsigned char *, unsigned char *, unsigned char *);
typedef struct {
  u64 fn, arg[5], paint, status, fault, stack, scratch[4], more[2];
} abi_ctx;
extern void abi_call(abi_ctx *);

typedef unsigned char byte;
extern const unsigned char vectors[];
#define CAP (2097152 + 8192 * 4 + 7)
#define ROW 4176
static byte lists[5][ROW] __attribute__((aligned(16)));
static byte original[5][ROW] __attribute__((aligned(16)));
static byte output[64] __attribute__((aligned(16)));
static byte scratch[CAP+32] __attribute__((aligned(16)));

static u64 read_word(const byte *p) {
  u64 n = 0;
  for (unsigned j = 0; j < 8; ++j) n |= (u64)p[j] << (8*j);
  return n;
}

static void put_word(byte *p, u64 n) {
  for (unsigned j = 0; j < 8; ++j) p[j] = (byte)(n >> (8*j));
}

static int run(void) {
  const byte *v = vectors;
  const unsigned widths[5] = {48, 8, 8, 2048, 48};
  for (unsigned i = 0; i < 80; ++i) {
    u64 capacity = read_word(v);
    u64 expected = read_word(v+8);
    if (capacity > CAP || capacity < 8) return 8;
    v += 16;
    const byte *values[5];
    unsigned counts[5];
    for (unsigned k = 0; k < 5; ++k) {
      u64 n = read_word(v);
      if (n > 2) return 9;
      counts[k] = (unsigned)n;
      values[k] = v + 8;
      v += 8 + n * widths[k];
    }
    for (unsigned pad = 0; pad < 2; ++pad) {
      for (unsigned fill = 0; fill < 2; ++fill) {
        byte poison = fill ? 0xa5 : 0x5a;
        unsigned off = 8 + pad*8;
        abi_ctx ctx;
        ctx.fn = (u64)crypto_kzg_compute_verify_cell_kzg_proof_batch_challenge;
        for (unsigned k = 0; k < 5; ++k) {
          for (unsigned j = 0; j < ROW; ++j) original[k][j] = poison;
          byte *p = original[k]+off;
          unsigned offset = 24 + 8*((pad+k)%2);
          unsigned bytes = widths[k]*counts[k];
          put_word(p, offset+bytes+8*fill);
          put_word(p+8, offset);
          put_word(p+16, counts[k]);
          for (unsigned j = 0; j < bytes; ++j) p[offset+j] = values[k][j];
          for (unsigned j = 0; j < ROW; ++j) lists[k][j] = original[k][j];
          ctx.arg[k] = (u64)(lists[k]+off);
        }
        for (unsigned j = 0; j < sizeof(output); ++j) output[j] = poison;
        for (unsigned j = 0; j < sizeof(scratch); ++j) scratch[j] = poison;
        put_word(scratch+off,capacity);
        ctx.more[0] = (u64)(scratch+off);
        ctx.more[1] = (u64)(output+off);
        ctx.paint = 4096;
        abi_call(&ctx);
        if (ctx.status != expected) return 1;
        if (ctx.fault || !ctx.stack || ctx.stack > STACK_BYTES) return 2;
        for (unsigned k = 0; k < 5; ++k)
          for (unsigned j = 0; j < ROW; ++j)
            if (lists[k][j] != original[k][j]) return 3;
        for (unsigned j = 0; j < sizeof(output); ++j) {
          int written = !expected && j >= off && j < off+32;
          if (output[j] != (written ? v[j-off] : poison)) return 4;
        }
        if (read_word(scratch+off) != capacity) return 5;
        for (unsigned j = 0; j < sizeof(scratch); ++j) {
          if (j >= off && j < off+8) continue;
          if (expected != 1 && expected != 15 && j >= off+8 && j < off+capacity) continue;
          if (scratch[j] != poison) return 6;
        }
      }
    }
    if (!expected) v += 32;
  }
  return v == vectors+297824 ? 0 : 7;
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
    if len(data) != 297824:
        raise ValueError("wrong EthLib challenge vector size")

    def check(target):
        profile, isa, march, stack, triple, runner = target
        with tempfile.TemporaryDirectory(prefix="kzg-compute-verify-cell-kzg-proof-batch-challenge-vectors-") as temp:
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
            return f"{profile}: {80 * 2 * 2} direct ABI vectors passed"

    def check_isa(isa):
        return [check(target) for target in TARGETS if target[1] == isa]

    with ThreadPoolExecutor(max_workers=3) as pool:
        for results in pool.map(check_isa, ("x86_64", "arm64", "riscv64")):
            for result in results:
                print(result, flush=True)


if __name__ == "__main__":
    main()
