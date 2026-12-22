"""Bind the two argument producers and call target at every p256 affine conversion site."""
from check_arm64_artifacts import require
from check_kzg_fr_mul_linked_images import elf_executable_bytes
from check_x25519_add_linked_images import macho_code_at, pe_code_at
from check_x25519_invert_linked_images import decode_call


# Offset from the checked leaf to the setup sequence, then its exact bytes.
# The final CALL/BL/JAL is decoded separately in each linked image.
SITES = {
    "arm64": [
        [-5600, "e0030291e1830391"],
        [-5292, "e0030291e1830391"],
        [-4304, "e0a30991e1230b91"],
        [-3100, "e0030691e1830791"],
    ],
    "x86_64": [
        [-7688, "488dbc2480000000488db424e0000000"],
        [-7304, "488dbc2480000000488db424e0000000"],
        [-5788, "488dbc2468020000488db424c8020000"],
        [-3985, "488dbc2480010000488db424e0010000"],
    ],
    "riscv64": [
        [-9146, "08018c11"],
        [-8100, "08018c11"],
        [-5766, "a814ac05"],
        [-3150, "08038c13"],
    ],
}


def validate(isa, prefix):
    for offset, expected in SITES[isa]:
        start = len(prefix) + offset
        setup = bytes.fromhex(expected)
        require(start >= 0 and prefix[start:start + len(setup)] == setup,
                f"{isa}: affine conversion arguments differ at leaf {offset:+d}")
        require(decode_call(isa, prefix, start + len(setup)) == len(prefix),
                f"{isa}: affine conversion target differs at leaf {offset:+d}")
    return len(SITES[isa])


def check(path, platform, isa, address):
    size = -SITES[isa][0][0]
    if platform == "linux":
        code = elf_executable_bytes(path, address - size, size)
    else:
        extract = pe_code_at if platform == "windows" else macho_code_at
        code = extract(path, isa, address - size, size, leaf="crypto_p256_point_affine")
    return validate(isa, code)
