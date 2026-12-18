#!/usr/bin/env python3
"""Run the BLS signature aggregation ABI on the five Linux build profiles."""
import argparse
from concurrent.futures import ThreadPoolExecutor
import subprocess
import sys
import tempfile
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
from check_bls_fp_neg_standard_vectors import ROOT
from test_bls_g2_uncompress_native import vectors as parse_vectors
from bls_g2_add_vectors import sum_points
from bls_g2_affine_vectors import affine
from bls_g2_compress_vectors import compress


TARGETS = (
    ("linux-x86_64", "x86_64", "-march=x86-64", 3392, "x86_64-linux-gnu", []),
    ("linux-x86_64-sha", "x86_64", "-march=x86-64", 3392, "x86_64-linux-gnu", []),
    ("linux-arm64", "arm64", "-march=armv8-a", 3552, "aarch64-linux-gnu", ["qemu-aarch64", "-cpu", "max"]),
    ("linux-arm64-sha", "arm64", "-march=armv8-a", 3552, "aarch64-linux-gnu", ["qemu-aarch64", "-cpu", "max"]),
    ("linux-riscv64", "riscv64", "-march=rv64gc -mabi=lp64d", 3600, "riscv64-linux-gnu", ["qemu-riscv64"]),
)


def source(vectors):
    def array(data):
        return "{ " + ", ".join(map(str, data)) + " }"

    rows = ["{ " + str(count) + ", " + array(signatures) + ", " + str(status) + ", " + array(want) + " }"
            for count, signatures, status, want in vectors]
    return r"""
typedef unsigned long long u64;
extern u64 crypto_bls_aggregate(const unsigned char *, unsigned char *);
typedef struct {
  u64 fn, arg[5], paint, status, fault, stack, scratch[4], more[2];
} abi_ctx;
extern void abi_call(abi_ctx *);

typedef unsigned char byte;
static const struct { byte count, signatures[768], status, want[96]; } vectors[] = {
ROWS
};

static int run(void) {
  for (unsigned row = 0; row < sizeof(vectors) / sizeof(vectors[0]); ++row) {
    for (unsigned pad = 0; pad < 2; ++pad) {
      for (unsigned fill = 0; fill < 2; ++fill) {
        const byte paint = fill ? 0x5a : 0xa5;
        _Alignas(16) byte input[832], copy[832], output[128];
        const u64 offset = pad ? 48 : 24, count = vectors[row].count;
        const u64 header[3] = {offset + 96 * count, offset, count};
        for (unsigned i = 0; i < 832; ++i) input[i] = paint;
        for (unsigned i = 0; i < 24; ++i) input[i] = ((const byte *)header)[i];
        for (unsigned i = 0; i < 96 * count; ++i) input[offset + i] = vectors[row].signatures[i];
        for (unsigned i = 0; i < 832; ++i) copy[i] = input[i];
        for (unsigned i = 0; i < 128; ++i) output[i] = paint;
        abi_ctx ctx;
        ctx.fn = (u64)crypto_bls_aggregate;
        ctx.arg[0] = (u64)input;
        ctx.arg[1] = (u64)(output + 16);
        ctx.arg[2] = 0;
        ctx.arg[3] = 0;
        ctx.arg[4] = ctx.more[0] = ctx.more[1] = 0;
        ctx.paint = 4096;
        abi_call(&ctx);
        if (ctx.status != vectors[row].status) return 1;
        if (ctx.fault != 0) return 5;
        if (!ctx.stack || ctx.stack > STACK_BYTES) return 6;
        for (unsigned i = 0; i < 832; ++i) if (input[i] != copy[i]) return 2;
        for (unsigned i = 0; i < 96; ++i) if (output[i+16] != (ctx.status == 0 ? vectors[row].want[i] : paint)) return 3;
        for (unsigned i = 0; i < 128; ++i) if ((i < 16 || i >= 112) && output[i] != paint) return 4;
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


def cases():
    # Include both signs of a point outside the subgroup. Aggregate only decompresses.
    rows = [(wire, p) for wire, p, _ in parse_vectors()]
    valid = [(wire, p) for wire, p in rows if p is not None]
    rejected = [item for item in rows if item[1] is None]
    identity, g, neg_g, q, neg_q = valid
    yield 0, bytes(768), 9, bytes(96)
    for seq in [[p] for p in valid] + [[a, b] for a in valid for b in valid] + [
            [g] * n for n in range(3, 9)] + [[g, q, neg_q, neg_g, identity, g, q], [q] * 8]:
        total = identity[1]
        for _, p in seq:
            total = sum_points(total, p)
        xy = affine(total[:2], total[2:4], total[4:]) if total[4:] != (0, 0) else ()
        yield len(seq), b"".join(item[0] for item in seq), 0, compress(total, xy)
    for bad in (rejected[0], rejected[195], rejected[-5], rejected[-1]):
        for i in range(8):
            seq = [g] * i + [bad] + [q] * (7 - i)
            yield len(seq), b"".join(item[0] for item in seq), 8, bytes(96)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--build", type=Path, default=ROOT / "build")
    args = parser.parse_args()
    build = args.build
    vectors = list(cases())

    def check(target):
        profile, isa, march, stack, triple, runner = target
        with tempfile.TemporaryDirectory(prefix="bls-aggregate-vectors-") as temp:
            directory = Path(temp)
            cfile = directory / "vectors.c"
            cfile.write_text(source(vectors).replace("STACK_BYTES", str(stack)))
            platform = profile.removesuffix("-sha")
            archive = "libasm-crypto-sha.a" if profile.endswith("-sha") else "libasm-crypto.a"
            exe = directory / "vectors"
            subprocess.run([
                "clang", "--target=" + triple, *march.split(), "-fuse-ld=lld", "-O2", "-Werror",
                "-ffreestanding", "-fno-builtin", "-nostdlib", "-static", "-Wl,-e,_start",
                "-I" + str(ROOT / "platform" / "linux"),
                str(cfile), str(ROOT / "tests" / "runner" / f"abi_{isa}.s"),
                str(build / platform / archive), "-o", str(exe),
            ], check=True)
            subprocess.run([*runner, str(exe)], check=True)
            return f"{profile}: {4 * len(vectors)} direct ABI vectors passed"

    def check_isa(isa):
        return [check(target) for target in TARGETS if target[1] == isa]

    with ThreadPoolExecutor(max_workers=3) as pool:
        for results in pool.map(check_isa, ("x86_64", "arm64", "riscv64")):
            for result in results:
                print(result, flush=True)


if __name__ == "__main__":
    main()
