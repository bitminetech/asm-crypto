#!/usr/bin/env python3
"""Compare the two batch verifiers and recovery with packed, typed EthLib vectors."""
import argparse
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
import struct
import subprocess
import sys
import tempfile

sys.path.insert(0, str(Path(__file__).resolve().parent))
from check_kzg_compute_cells_and_kzg_proofs_vectors import ROOT, TARGETS

# Name, list strides, status sequence and documented stack bounds in ISA order.
CASES = {
    "blob": ("verify_blob_kzg_proof_batch", (131072, 48, 48),
             (1, 15, 15, 13, 10, 14, 13, 14, 0, 0, 0, 0, 0, 0), (3856, 4032, 4064)),
    "cell": ("verify_cell_kzg_proof_batch", (48, 8, 2048, 48),
             (1, 15, 15, 15, 16, 13, 10, 14, 13, 10, 0, 0, 0, 0, 0, 0, 0), (3952, 4096, 4064)),
    "recover": ("recover_cells_and_kzg_proofs", (8, 2048),
                (1, 15, 19, 20, 16, 18, 18, 10, 0, 0, 0, 0, 0), (2448, 2560, 2720)),
}


def vector_payload(op, data):
    """Check the typed table, then replay it with independently padded list parts."""
    _, strides, statuses, _ = CASES[op]
    cursor = 1198368
    flags = []
    padded = bytearray()

    def read():
        nonlocal cursor
        value, = struct.unpack_from("<Q", data, cursor)
        cursor += 8
        return value

    for status in statuses:
        if not 8 <= read() <= 2097152 + 3*8192 or read() != status:
            raise ValueError("unexpected capacity or reference status")
        padded.extend(data[cursor-16:cursor])
        for i, stride in enumerate(strides):
            size, offset, count = read(), read(), read()
            if offset != 24 or size != offset + count * stride or size > 264216:
                raise ValueError("invalid vector list")
            # The header, initial gap and unused suffix are outside the list value.
            gap = 8 * (i + 1)
            padded.extend(struct.pack("<QQQ", size + gap + 16, offset + gap, count))
            padded.extend(bytes([0x91 + i]) * gap)
            padded.extend(data[cursor:cursor + size - offset])
            padded.extend(bytes([0xee - i]) * 16)
            cursor += size - offset
        if not status:
            start = cursor
            if op == "recover":
                cursor += 268288
            else:
                flags.append(read())
            padded.extend(data[start:cursor])
    expected = {"blob": [1, 0, 1, 1, 1, 0], "cell": [1, 0, 1, 1, 1, 1, 0], "recover": []}
    if flags != expected[op]:
        raise ValueError("unexpected validity for the EthLib verification batches")
    if cursor != len(data):
        raise ValueError("inconsistent vector size")
    return data + padded


HARNESS = r"""
typedef unsigned long long u64;
typedef unsigned char byte;
extern u64 ENTRY(void);
typedef struct {
  u64 fn, arg[5], paint, status, fault, stack, scratch[4], more[2];
} abi_ctx;
extern void abi_call(abi_ctx *);
extern const byte vectors[];
static byte settings[1198368] __attribute__((aligned(16)));
static byte scratch[2097152 + 3*8192 + 32] __attribute__((aligned(16)));
static byte output[262144+32] __attribute__((aligned(16)));
static byte proofs[6144+32] __attribute__((aligned(16)));
static u64 number(const byte *p) {
  u64 x = 0;
  for (unsigned j = 0; j < 8; ++j) x |= (u64)p[j] << (8*j);
  return x;
}
static int run(void) {
  for (unsigned i = 0; i < sizeof(settings); ++i)
    settings[i] = vectors[i];
  const byte *v = vectors+sizeof(settings);
  for (unsigned row = 0; row < ROWS; ++row) {
    const byte *header = v;
    u64 capacity = number(v), status = number(v+8);
    v += 16;
    const byte *inputs[4];
    for (unsigned j = 0; j < LISTS; ++j) {
      inputs[j] = v;
      v += number(v);
    }
    for (unsigned variant = 0; variant < 2; ++variant) {
      unsigned off = 8 + 8*variant;
      byte poison = variant ? 0x5a : 0xa5;
      for (unsigned j = 0; j < sizeof(scratch); ++j)
        scratch[j] = j >= off && j < off+8 ? header[j-off] : poison;
      for (unsigned j = 0; j < sizeof(output); ++j) output[j] = poison;
      for (unsigned j = 0; j < sizeof(proofs); ++j) proofs[j] = poison;
      abi_ctx ctx;
      ctx.fn = (u64)ENTRY;
      ctx.arg[0] = (u64)settings;
      for (unsigned j = 0; j < LISTS; ++j) ctx.arg[1+j] = (u64)inputs[j];
      ctx.more[0] = ctx.more[1] = 0;
#if LISTS == 4
      ctx.more[0] = (u64)(scratch+off);
      ctx.more[1] = (u64)(output+off);
#elif LISTS == 3
      ctx.arg[4] = (u64)(scratch+off);
      ctx.more[0] = (u64)(output+off);
#else
      ctx.arg[3] = (u64)(scratch+off);
      ctx.arg[4] = (u64)(output+off);
      ctx.more[0] = (u64)(proofs+off);
#endif
      ctx.paint = 4096;
      abi_call(&ctx);
      if (ctx.status != status) return 10+row;
      if (ctx.fault) return 30+row;
      if (ctx.stack > STACK_BYTES) return 50+row;
      for (unsigned j = 0; j < sizeof(output); ++j) {
        int written = !status && j >= off && j < off+OUTPUT_BYTES;
        if (output[j] != (written ? v[j-off] : poison)) return 70+row;
      }
      for (unsigned j = 0; j < sizeof(proofs); ++j) {
        int written = LISTS == 2 && !status && j >= off && j < off+6144;
        if (proofs[j] != (written ? v[262144+j-off] : poison)) return 90+row;
      }
      for (unsigned j = 0; j < sizeof(scratch); ++j) {
        if (status != 1 && j >= off+8 && j < off+capacity) continue;
        if (scratch[j] != (j >= off && j < off+8 ? header[j-off] : poison)) return 110+row;
      }
      for (unsigned i = 0; i < sizeof(settings); ++i)
        if (settings[i] != vectors[i])
          return 130+row;
    }
    if (!status) v += LISTS == 2 ? 268288 : 8;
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


def run(op, data):
    data = vector_payload(op, data)
    name, strides, statuses, stack = CASES[op]
    with tempfile.TemporaryDirectory() as tmp:
        directory = Path(tmp)
        (directory / "cases.bin").write_bytes(data)
        (directory / "cases.s").write_text(
            '.section .rodata\n.balign 16\n.global vectors\nvectors:\n.incbin "cases.bin"\n')
        (directory / "vectors.c").write_text(HARNESS)

        def check(target):
            profile, isa, march, _, triple, runner = target
            limit = stack[("x86_64", "arm64", "riscv64").index(isa)]
            archive = "libasm-crypto-sha.a" if profile.endswith("-sha") else "libasm-crypto.a"
            path = ROOT / "build" / profile.removesuffix("-sha") / archive
            exe = directory / profile
            subprocess.run([
                "clang", "--target=" + triple, *march.split(), "-fuse-ld=lld", "-O2", "-Werror",
                "-ffreestanding", "-fno-builtin", "-nostdlib", "-static", "-Wl,-e,_start",
                "-DENTRY=crypto_kzg_" + name, f"-DSTACK_BYTES={limit}", f"-DROWS={2*len(statuses)}",
                f"-DLISTS={len(strides)}", "-DOUTPUT_BYTES=" + ("262144" if op == "recover" else "8"),
                "-I" + str(ROOT / "platform/linux"), "vectors.c", "cases.s",
                ROOT / f"tests/runner/abi_{isa}.s", path, "-o", exe], cwd=directory, check=True)
            subprocess.run([*runner, exe], check=True)
            return f"{profile}: {len(statuses)*4} crypto_kzg_{name} ABI vectors passed"

        with ThreadPoolExecutor(max_workers=5) as pool:
            for line in pool.map(check, TARGETS):
                print(line)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("op", choices=CASES)
    parser.add_argument("reference_input", type=Path)
    args = parser.parse_args()
    run(args.op, args.reference_input.read_bytes())
