"""Bind the two argument producers and call target at every secp256k1 affine conversion site."""
from check_arm64_artifacts import require
from check_kzg_fr_mul_linked_images import elf_executable_bytes
from check_x25519_add_linked_images import macho_code_at, pe_code_at
from check_x25519_invert_linked_images import decode_call


# Offset from the checked leaf to the setup sequence, then its exact bytes.
# The final CALL/BL/JAL is decoded separately in each linked image.
SITES = {
    "arm64": (
        # Public key
        (-5280, "e0030291e1830391"),
        # Decompression
        (-5112, "e0030091e1830191"),
        # ECDH
        (-4812, "e0030291e1830391"),
        # Signing
        (-3808, "e0a30991e1230b91"),
        # Verification
        (-2552, "e0030691e1830791"),
    ),
    "riscv64": (
        # Public key
        (-9066, "08018c11"),
        # Decompression
        (-8692, "0a858c10"),
        # ECDH
        (-7652, "08018c11"),
        # Signing
        (-5302, "a814ac05"),
        # Verification
        (-2502, "08038c13"),
    ),
    "x86_64": (
        # Public key
        (-7480, "488dbc2480000000488db424e0000000"),
        # Decompression
        (-7301, "4889e7488d742460"),
        # ECDH
        (-6936, "488dbc2480000000488db424e0000000"),
        # Signing
        (-5388, "488dbc2468020000488db424c8020000"),
        # Verification
        (-3498, "488dbc2480010000488db424e0010000"),
    ),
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
        code = extract(path, isa, address - size, size, leaf="crypto_secp256k1_point_affine")
    return validate(isa, code)
