#!/usr/bin/env python3
"""Run the XMD worker and checked entry ABIs on the five Linux build profiles."""
import argparse
from concurrent.futures import ThreadPoolExecutor
import subprocess
import sys
import tempfile
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
from hashlib import sha256
from check_bls_xmd_linked_images import ROOT


TARGETS = (
    ("linux-x86_64", "x86_64", "-march=x86-64", (592, 656), "x86_64-linux-gnu", []),
    ("linux-x86_64-sha", "x86_64", "-march=x86-64", (592, 656), "x86_64-linux-gnu", []),
    ("linux-arm64", "arm64", "-march=armv8-a", (512, 608), "aarch64-linux-gnu", ["qemu-aarch64", "-cpu", "max"]),
    ("linux-arm64-sha", "arm64", "-march=armv8-a", (512, 608), "aarch64-linux-gnu", ["qemu-aarch64", "-cpu", "max"]),
    ("linux-riscv64", "riscv64", "-march=rv64gc -mabi=lp64d", (592, 704), "riscv64-linux-gnu", ["qemu-riscv64"]),
)


def expand(m, d, n):
    def digest(b):
        return sha256(b).digest()

    def data(size):
        return bytes((37 * i + 11) % 256 for i in range(size))

    dst = data(d)
    if d > 255:
        dst = digest(b"H2C-OVERSIZE-DST-" + dst)
    suffix = dst + bytes([len(dst)])
    seed = digest(bytes(64) + data(m) + n.to_bytes(2, "big") + bytes(1) + suffix)
    block = bytes(32)
    output = bytearray()
    for i in range(1, (n + 31) // 32 + 1):
        block = digest(bytes(x ^ y for x, y in zip(seed, block)) + bytes([i]) + suffix)
        output.extend(block)
    return output[:n]


def cases(checked):
    for m, d, n in [(0, 0, 0), (0, 1, 1), (1, 0, 31), (55, 255, 32), (56, 256, 33),
                    (63, 300, 64), (64, 19, 65), (88, 20, 96), (129, 32, 256), (5, 256, 8160),
                    (17, 501, 127), (233, 252, 128), (513, 0, 129), (0, 255, 8160)]:
        work = 4096 + m + d if checked else 368 + max(323 + m, 17 + d)
        yield m, d, n, work, 24 + n, 0, expand(m, d, n)
        yield m, d, n, work + 23, 55 + n, 0, expand(m, d, n)
        if checked:
            yield m, d, n, work - 1, 24 + n, 1, bytes(1)
            yield m, d, n, work, 23 + n, 1, bytes(1)
    if checked:
        for n in [8161, 65535, 65536, 2**64 - 1]:
            yield 2, 256, n, 8, 8, 11, bytes(1)


def source(vectors):
    rows = ["{ " + ", ".join(str(x) + "ULL" for x in row[:-1]) + ", { " +
            ", ".join(map(str, row[-1] or bytes(1))) + " } }" for row in vectors]
    return r"""
typedef unsigned long long u64;
extern u64 crypto_bls_expand_message_xmd(const void *, const void *, const void *, void *, void *);
typedef struct {
  u64 fn, arg[5], paint, status, fault, stack, scratch[4], more[2];
} abi_ctx;
extern void abi_call(abi_ctx *);

typedef unsigned char byte;
static const struct { u64 m, d, n, work, size, status; byte want[8160]; } vectors[] = {
ROWS
};

static void store(byte *dst, u64 value) {
  for (unsigned j = 0; j < 8; ++j) dst[j] = value >> (8 * j);
}

static void prepare(byte *p, u64 offset, u64 count, byte fill) {
  for (unsigned j = 0; j < 640; ++j) p[j] = fill;
  store(p, count + offset);
  store(p + 8, offset);
  store(p + 16, count);
  for (unsigned j = 0; j < count; ++j) p[offset+j] = 37*j + 11;
}

static int run(void) {
  for (unsigned row = 0; row < sizeof(vectors) / sizeof(vectors[0]); ++row) {
    const typeof(vectors[0]) *v = &vectors[row];
    for (unsigned pad = 0; pad < 2; ++pad) {
      for (unsigned fill = 0; fill < 2; ++fill) {
        const byte paint = fill ? 0x5a : 0xa5;
        _Alignas(16) byte msg[640], dst[640], copy[640], work[6144], out[8320], expected[24];
        const u64 offset = pad ? 47 : 24;
        u64 n = v->n;
        prepare(msg, offset, v->m, paint);
        prepare(dst, offset, v->d, paint);
        for (unsigned i = 0; i < sizeof(work); ++i) work[i] = paint;
        for (unsigned i = 0; i < sizeof(out); ++i) out[i] = paint;
        store(work+16, v->work);
        store(out+16, v->size);
        abi_ctx ctx;
        ctx.fn = (u64)crypto_bls_expand_message_xmd - DELTA;
        ctx.arg[0] = (u64)msg;
        ctx.arg[1] = (u64)dst;
        ctx.arg[2] = (u64)&n;
        ctx.arg[3] = (u64)(work+16);
        ctx.arg[4] = (u64)(out+16);
        ctx.more[0] = ctx.more[1] = 0;
        ctx.paint = 4096;
        abi_call(&ctx);
        if (ctx.status != v->status || n != v->n) return 1;
        if (ctx.fault != 0) return 5;
        if (!ctx.stack || ctx.stack > STACK_BYTES) return 6;
        prepare(copy, offset, v->m, paint);
        for (unsigned i = 0; i < 640; ++i) if (msg[i] != copy[i]) return 2;
        prepare(copy, offset, v->d, paint);
        for (unsigned i = 0; i < 640; ++i) if (dst[i] != copy[i]) return 7;
        store(expected, v->work);
        for (unsigned i = 0; i < sizeof(work); ++i) {
          if (!v->status && i >= 16 && i < 16+v->work) continue;
          if (work[i] != (i >= 16 && i < 24 ? expected[i-16] : paint)) return 4;
        }
        store(expected, v->size);
        store(expected+8, 24);
        store(expected+16, n);
        for (unsigned i = 0; i < sizeof(out); ++i) {
          if (i >= 16 && i < (v->status ? 24 : 40)) {
            if (out[i] != expected[i-16]) return 3;
          } else if (!v->status && i >= 40 && i < 40+n) {
            if (out[i] != v->want[i-40]) return 8;
          } else if (out[i] != paint) return 9;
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


def distance(path):
    symbols = {fields[2]: int(fields[0], 16)
               for line in subprocess.check_output(["llvm-nm", path], text=True).splitlines()
               if len(fields := line.split()) == 3 and fields[2] in
               {"crypto_bls_expand_message_xmd", "crypto_bls_xmd"}}
    return symbols["crypto_bls_expand_message_xmd"] - symbols["crypto_bls_xmd"]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--build", type=Path, default=ROOT / "build")
    parser.add_argument("--entry", required=True, choices=["xmd", "expand_message_xmd"])
    args = parser.parse_args()
    build = args.build
    checked = args.entry == "expand_message_xmd"
    vectors = list(cases(checked))

    def check(target):
        profile, isa, march, stack, triple, runner = target
        with tempfile.TemporaryDirectory(prefix="bls-xmd-vectors-") as temp:
            directory = Path(temp)
            cfile = directory / "vectors.c"
            platform = profile.removesuffix("-sha")
            archive = "libasm-crypto-sha.a" if profile.endswith("-sha") else "libasm-crypto.a"
            # Keep the local worker private and validate its relative address after linking.
            delta = 0 if checked else distance(build / platform / ("runner-sha" if profile.endswith("-sha") else "runner"))
            cfile.write_text(source(vectors).replace("STACK_BYTES", str(stack[checked])).replace("DELTA", str(delta)))
            exe = directory / "vectors"
            subprocess.run([
                "clang", "--target=" + triple, *march.split(), "-fuse-ld=lld", "-O2", "-Werror",
                "-ffreestanding", "-fno-builtin", "-nostdlib", "-static", "-Wl,-e,_start",
                "-I" + str(ROOT / "platform" / "linux"),
                str(cfile), str(ROOT / "tests" / "runner" / f"abi_{isa}.s"),
                str(build / platform / archive), "-o", str(exe),
            ], check=True)
            if not checked and distance(exe) != delta:
                raise ValueError(f"{profile} changed XMD worker displacement")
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
