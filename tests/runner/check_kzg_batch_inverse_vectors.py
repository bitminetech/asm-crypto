#!/usr/bin/env python3
"""Run the KZG batch inverse ABI on the five Linux build profiles."""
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
    ("linux-x86_64", "x86_64", "-march=x86-64", 336, "x86_64-linux-gnu", []),
    ("linux-x86_64-sha", "x86_64", "-march=x86-64", 336, "x86_64-linux-gnu", []),
    ("linux-arm64", "arm64", "-march=armv8-a", 352, "aarch64-linux-gnu", ["qemu-aarch64", "-cpu", "max"]),
    ("linux-arm64-sha", "arm64", "-march=armv8-a", 352, "aarch64-linux-gnu", ["qemu-aarch64", "-cpu", "max"]),
    ("linux-riscv64", "riscv64", "-march=rv64gc -mabi=lp64d", 464, "riscv64-linux-gnu", ["qemu-riscv64"]),
)


def source(vectors):
    def array(data):
        return "{ " + ", ".join(map(str, data)) + " }"

    rows = [array(entry) for entry in vectors]
    return r"""
typedef unsigned long long u64;
extern u64 crypto_kzg_batch_inverse(const unsigned char *, const u64 *, unsigned char *);
typedef struct {
  u64 fn, arg[5], paint, status, fault, stack, scratch[4], more[2];
} abi_ctx;
extern void abi_call(abi_ctx *);

typedef unsigned char byte;
static const byte vectors[27][1032] __attribute__((aligned(16))) = {
ROWS
};

static int run(void) {
  for (unsigned i = 0; i < 27; ++i) {
    const byte *v = vectors[i];
    for (unsigned pad = 0; pad < 2; ++pad) {
      for (unsigned fill = 0; fill < 2; ++fill) {
        u64 n = v[0];
        byte src[544] __attribute__((aligned(16)));
        byte dst[544] __attribute__((aligned(16)));
        const byte poison = fill ? 0xa5 : 0x5a;
        unsigned off = 8 + pad*8;
        for (unsigned j = 0; j < 544; ++j) {
          dst[j] = poison;
          src[j] = j >= off && j < off+32*n ? v[8+j-off] : poison;
        }
        abi_ctx ctx;
        ctx.fn = (u64)crypto_kzg_batch_inverse;
        ctx.arg[0] = (u64)(src+off);
        ctx.arg[1] = (u64)&n;
        ctx.arg[2] = (u64)(dst+off);
        ctx.arg[3] = ctx.arg[4] = ctx.more[0] = ctx.more[1] = 0;
        ctx.paint = 4096;
        abi_call(&ctx);
        if (ctx.status != 0 || n != v[0]) return 1;
        if (ctx.fault || !ctx.stack || ctx.stack > STACK_BYTES) return 2;
        for (unsigned j = 0; j < 544; ++j) {
          int active = j >= off && j < off+32*n;
          if (src[j] != (active ? v[8+j-off] : poison)) return 3;
          if (dst[j] != (active ? v[520+j-off] : poison)) return 4;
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
    if len(data) != 27 * 1032:
        raise ValueError("wrong EthLib batch count")
    vectors = [data[i:i+1032] for i in range(0, len(data), 1032)]
    if any(int.from_bytes(row[:8], "little") > 16 for row in vectors):
        raise ValueError("batch does not fit the test buffer")

    def check(target):
        profile, isa, march, stack, triple, runner = target
        with tempfile.TemporaryDirectory(prefix="kzg-batch-inverse-vectors-") as temp:
            directory = Path(temp)
            cfile = directory / "vectors.c"
            cfile.write_text(source(vectors).replace("STACK_BYTES", str(stack)))
            platform = profile.removesuffix("-sha")
            archive = "libasm-crypto-sha.a" if profile.endswith("-sha") else "libasm-crypto.a"
            obj = build / platform / archive
            member = "bls12381x.o" if isa == "x86_64" and profile.endswith("-sha") else "bls12381.o"
            local = directory / "private.o"
            local.write_bytes(subprocess.check_output(["llvm-ar", "p", obj, member]))
            globalize_elf_symbol(local, "crypto_kzg_batch_inverse")
            exe = directory / "vectors"
            subprocess.run([
                "clang", "--target=" + triple, *march.split(), "-fuse-ld=lld", "-O2", "-Werror",
                "-ffreestanding", "-fno-builtin", "-nostdlib", "-static", "-Wl,-e,_start",
                "-I" + str(ROOT / "platform" / "linux"),
                str(cfile), str(ROOT / "tests" / "runner" / f"abi_{isa}.s"),
                str(local), str(obj), "-o", str(exe),
            ], check=True)
            subprocess.run([*runner, str(exe)], check=True)
            return f"{profile}: {27 * 2 * 2} direct ABI vectors passed"

    def check_isa(isa):
        return [check(target) for target in TARGETS if target[1] == isa]

    with ThreadPoolExecutor(max_workers=3) as pool:
        for results in pool.map(check_isa, ("x86_64", "arm64", "riscv64")):
            for result in results:
                print(result, flush=True)


if __name__ == "__main__":
    main()
