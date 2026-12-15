#!/usr/bin/env python3
"""Run the BLS key cache fill ABI on the five Linux build profiles."""
import argparse
from concurrent.futures import ThreadPoolExecutor
import subprocess
import sys
import tempfile
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
from check_bls_fp_neg_standard_vectors import ROOT


TARGETS = (
    ("linux-x86_64", "x86_64", "-march=x86-64", 2720, "x86_64-linux-gnu", []),
    ("linux-x86_64-sha", "x86_64", "-march=x86-64", 2720, "x86_64-linux-gnu", []),
    ("linux-arm64", "arm64", "-march=armv8-a", 2880, "aarch64-linux-gnu", ["qemu-aarch64", "-cpu", "max"]),
    ("linux-arm64-sha", "arm64", "-march=armv8-a", 2880, "aarch64-linux-gnu", ["qemu-aarch64", "-cpu", "max"]),
    ("linux-riscv64", "riscv64", "-march=rv64gc -mabi=lp64d", 3024, "riscv64-linux-gnu", ["qemu-riscv64"]),
)


def source(vectors):
    def array(data):
        return "{ " + ", ".join(map(str, data)) + " }"

    rows = [array(entry) for entry in vectors]
    return r"""
typedef unsigned long long u64;
extern u64 crypto_bls_key_cache_fill(const unsigned char *, const u64 *, const u64 *, unsigned char *);
typedef struct {
  u64 fn, arg[5], paint, status, fault, stack, scratch[4], more[2];
} abi_ctx;
extern void abi_call(abi_ctx *);

typedef unsigned char byte;
static const byte vectors[7][152] = {
ROWS
};

static int run(void) {
  static const u64 ranges[][3] = {
    {0, 0, 0}, {0, 7, 0}, {0, 7, 7}, {2, 3, 7}, {1, ~0ULL, 7},
    {~0ULL, 2, 7}, {7, ~0ULL, 7}, {4, 0, 7}, {3, 5, 7}, {0, 1, 1}
  };
  static const u64 strides[] = {0, 48, 64};
  for (unsigned row = 0; row < sizeof(ranges) / sizeof(ranges[0]); ++row) {
    for (unsigned variant = 0; variant < 3; ++variant) {
      for (unsigned pad = 0; pad < 2; ++pad) {
        const byte paint = pad ? 0x5a : 0xa5;
        const u64 stride = strides[variant], offset = pad ? 56 : 32;
        u64 first = ranges[row][0], count = ranges[row][1], cap = ranges[row][2];
        const u64 header[4] = {offset + 152 * cap, stride, offset, cap};
        _Alignas(16) byte keys[448], copy[448], storage[1152], want[1152];
        byte *cache = storage + 16;
        for (unsigned j = 0; j < 1152; ++j) storage[j] = paint;
        for (unsigned j = 0; j < 448; ++j) keys[j] = paint;
        for (unsigned j = 0; j < 32; ++j) cache[j] = ((const byte *)header)[j];
        for (unsigned i = 0; i < cap; ++i) {
          byte *entry = cache + offset + 152*i;
          unsigned src = stride ? i : pad;
          for (unsigned j = 0; j < 48; ++j) keys[stride*i+j] = vectors[src][8+j];
          if (i % 3 == 0) {
            for (unsigned j = 0; j < 8; ++j) entry[j] = 0;
          } else {
            unsigned prior = i % 3 == 1 ? src : (src + 1) % 7;
            for (unsigned j = 0; j < 152; ++j) entry[j] = vectors[prior][j];
          }
        }
        for (unsigned j = 0; j < 448; ++j) copy[j] = keys[j];
        for (unsigned j = 0; j < 1152; ++j) want[j] = storage[j];
        for (unsigned i = 0; i < cap; ++i) {
          if (i < first || i - first >= count) continue;
          unsigned src = stride ? i : pad;
          unsigned n = vectors[src][0] == 1 ? 152 : 56;
          for (unsigned j = 0; j < n; ++j) want[16 + offset + 152*i+j] = vectors[src][j];
        }
        for (unsigned pass = 0; pass < 2; ++pass) {
          abi_ctx ctx;
          ctx.fn = (u64)crypto_bls_key_cache_fill;
          ctx.arg[0] = (u64)keys;
          ctx.arg[1] = (u64)&first;
          ctx.arg[2] = (u64)&count;
          ctx.arg[3] = (u64)cache;
          ctx.arg[4] = ctx.more[0] = ctx.more[1] = 0;
          ctx.paint = 4096;
          abi_call(&ctx);
          if (ctx.status != 0) return 1;
          if (first != ranges[row][0] || count != ranges[row][1]) return 2;
          if (ctx.fault != 0 || !ctx.stack || ctx.stack > STACK_BYTES) return 3;
          for (unsigned j = 0; j < 448; ++j) if (keys[j] != copy[j]) return 4;
          for (unsigned j = 0; j < 1152; ++j) if (storage[j] != want[j]) return 5;
        }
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
""".replace("ROWS", ",\n".join(rows))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--build", type=Path, default=ROOT / "build")
    parser.add_argument("--reference-input", required=True, type=Path)
    args = parser.parse_args()
    build = args.build
    data = args.reference_input.read_bytes()
    if len(data) != 7 * 152:
        raise ValueError("wrong EthLib entry count")
    vectors = [data[i:i+152] for i in range(0, len(data), 152)]
    if {int.from_bytes(v[:8], "little") for v in vectors} != {1, 2}:
        raise ValueError("expected successful and rejected keys")

    def check(target):
        profile, isa, march, stack, triple, runner = target
        with tempfile.TemporaryDirectory(prefix="bls-key-cache-fill-vectors-") as temp:
            directory = Path(temp)
            cfile = directory / "vectors.c"
            cfile.write_text(source(vectors).replace("STACK_BYTES", str(stack)))
            platform = profile.removesuffix("-sha")
            archive = "libasm-crypto-sha.a" if profile.endswith("-sha") else "libasm-crypto.a"
            obj = build / platform / archive
            exe = directory / "vectors"
            subprocess.run([
                "clang", "--target=" + triple, *march.split(), "-fuse-ld=lld", "-O2", "-Werror",
                "-ffreestanding", "-fno-builtin", "-nostdlib", "-static", "-Wl,-e,_start",
                "-I" + str(ROOT / "platform" / "linux"),
                str(cfile), str(ROOT / "tests" / "runner" / f"abi_{isa}.s"),
                str(obj), "-o", str(exe),
            ], check=True)
            subprocess.run([*runner, str(exe)], check=True)
            return f"{profile}: {10 * 3 * 2 * 2} direct ABI vectors passed"

    def check_isa(isa):
        return [check(target) for target in TARGETS if target[1] == isa]

    with ThreadPoolExecutor(max_workers=3) as pool:
        for results in pool.map(check_isa, ("x86_64", "arm64", "riscv64")):
            for result in results:
                print(result, flush=True)


if __name__ == "__main__":
    main()
