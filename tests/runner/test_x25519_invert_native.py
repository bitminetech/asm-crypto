#!/usr/bin/env python3
"""Exercise the linked X25519 inversion leaf and its input-first core ABI."""
import argparse
from pathlib import Path
import random
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from test_x25519_add_native import HARNESS, P, ROOT, W, limbs, run_cases

INVERT_HARNESS = (
    HARNESS.replace(
        "#include <string.h>",
        "#include <string.h>\n"
        "#if defined(__x86_64__)\n#define INVERT_FRAME 208\n"
        "#elif defined(__aarch64__)\n#define INVERT_FRAME 224\n"
        "#else\n#define INVERT_FRAME 240\n#endif",
    )
    .replace("const uint64_t *, const uint64_t *, uint64_t *", "const uint64_t *, uint64_t *")
    .replace("uint64_t a[4], b[4], expected[4]; unsigned offset;", "uint64_t a[4], expected[4];")
    .replace("        memcpy(in + test->offset, test->b, sizeof(test->b));\n", "")
    .replace("(uintptr_t)in, (uintptr_t)(in + test->offset), (uintptr_t)(out + 1)",
             "(uintptr_t)(in + 1), (uintptr_t)(out + 1)")
    .replace("memcpy(in, test->a", "memcpy(in + 1, test->a")
    .replace("STACK_BYTES", "INVERT_FRAME")
)


def folded_product(a, b):
    value = a * b
    for _ in range(3):
        carry, low = divmod(value, W)
        value = low + 38 * carry
    return value


def representatives():
    rng = random.Random(0x255191A)
    inputs = {0, 1, W - 1}
    for center in (0, 2**64, 2**128, 2**192, P, 2**255, 2 * P, W):
        inputs.update(a for delta in range(-40, 41) if 0 <= (a := center + delta) < W)
    for i in range(256):
        inputs.add(1 << i)
        inputs.add((W - 1) ^ (1 << i))
    inputs.update(rng.randrange(W) for _ in range(256))
    return sorted(inputs)


def vectors():
    for a in representatives():
        result = 1
        for bit in range(254, -1, -1):
            result = folded_product(result, result)
            if ((P - 2) >> bit) & 1:
                result = folded_product(result, a)
        assert 0 <= result < W and result % P == pow(a, P - 2, P)
        yield f"{{{{{limbs(a)}}}, {{{limbs(result)}}}}}"


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--build", type=Path, default=ROOT / "build")
    parser.add_argument("--reference-vectors", action="store_true",
                        help="print the native boundary grid and Python field residues")
    args = parser.parse_args()
    if args.reference_vectors:
        for a in representatives():
            print(a, pow(a, P - 2, P))
        return
    run_cases(args.build, "crypto_x25519_invert", "field inversion", vectors(), INVERT_HARNESS)


if __name__ == "__main__":
    main()
