#!/usr/bin/env python3
"""Exercise the public X25519 core ABI, input overlap, and output-store policy."""
import argparse
from pathlib import Path
import random
import subprocess
import sys
import tempfile

sys.path.insert(0, str(Path(__file__).resolve().parent))
from test_x25519_add_native import HARNESS, P, ROOT, TARGETS, W, limbs

LADDER_HARNESS = (
    HARNESS.replace(
        "#include <string.h>",
        "#include <string.h>\n"
        "#if defined(__x86_64__)\n#define LADDER_FRAME 784\n"
        "#elif defined(__aarch64__)\n#define LADDER_FRAME 832\n"
        "#else\n#define LADDER_FRAME 864\n#endif",
    )
    .replace("unsigned offset;", "unsigned offset, status;")
    .replace("if (ctx.status ||", "if (ctx.status != test->status ||")
    .replace("memcmp(out + 1, test->expected, sizeof(test->expected))",
             "memcmp(out + 1, test->status ? before_out : test->expected, sizeof(test->expected))")
    .replace("        memcpy(in, test->a",
             "        uint64_t before_out[4];\n        memcpy(before_out, out + 1, sizeof(before_out));\n"
             "        memcpy(in, test->a")
    .replace("STACK_BYTES", "LADDER_FRAME")
)


def x25519(scalar, coordinate):
    scalar = (scalar & ((1 << 254) - 8)) | (1 << 254)
    x1 = (coordinate % (1 << 255)) % P
    x2, z2, x3, z3, previous = 1, 0, x1, 1, 0
    for bit_index in range(254, -1, -1):
        bit = (scalar >> bit_index) & 1
        if bit != previous:
            x2, x3, z2, z3 = x3, x2, z3, z2
        previous = bit
        a, b, c, d = (x2 + z2) % P, (x2 - z2) % P, (x3 + z3) % P, (x3 - z3) % P
        aa, bb, da, cb = a * a % P, b * b % P, d * a % P, c * b % P
        e = (aa - bb) % P
        x3, z3 = (da + cb) ** 2 % P, x1 * (da - cb) ** 2 % P
        x2, z2 = aa * bb % P, e * (aa + 121665 * e) % P
    if previous:
        x2, z2 = x3, z3
    return x2 * pow(z2, P - 2, P) % P


def vectors():
    rng = random.Random(0x25519)
    edge = [0, 1, 9, 18, 19, P - 1, P, P + 1, P + 9, 2**255, 2**255 + 9, W - 1]
    cases = [(a, b, 4) for a in edge for b in edge]
    cases += [(a, a, 0) for a in edge]
    for offset in (1, 2, 3):
        for _ in range(12):
            data = rng.getrandbits(64 * (4 + offset))
            cases.append((data % W, data >> (64 * offset), offset))
    for a, b, offset in cases:
        result = x25519(a, b)
        yield f"{{{{{limbs(a)}}}, {{{limbs(b)}}}, {{{limbs(result)}}}, {offset}, {0 if result else 7}}}"


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--build", type=Path, default=ROOT / "build")
    args = parser.parse_args()
    harness = (LADDER_HARNESS.replace("X25519_LEAF", "crypto_x25519")
               .replace("OPERATION", "public ladder").replace("ROWS", ",\n".join(vectors())))
    with tempfile.TemporaryDirectory() as directory:
        source = Path(directory) / "test.c"
        source.write_text(harness)
        for isa, (target, flags, emulator, _) in TARGETS.items():
            profiles = ("",) if isa == "riscv64" else ("", "-sha")
            for suffix in profiles:
                archive = (args.build / f"linux-{isa}" / f"libasm-crypto{suffix}.a").resolve()
                abi = ROOT / f"tests/runner/abi_{isa}.s"
                binary = Path(directory) / f"x25519-{isa}{suffix}"
                subprocess.run(["clang", "--target=" + target, *flags, "-Werror", "-Wall", "-Wextra",
                                "-O2", "-static", "-fuse-ld=lld", f"-I{ROOT / "platform/linux"}", source, abi, archive, "-o", binary],
                               check=True)
                print(f"linux-{isa}{suffix}", flush=True)
                subprocess.run([*emulator, binary], check=True)


if __name__ == "__main__":
    main()
