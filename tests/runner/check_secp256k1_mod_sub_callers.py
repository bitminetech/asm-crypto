"""Bind the four argument producers and call target at every secp256k1 subtraction site."""
from check_arm64_artifacts import require
from check_kzg_fr_mul_linked_images import elf_executable_bytes
from check_x25519_add_linked_images import macho_code_at, pe_code_at
from check_x25519_invert_linked_images import decode_call


# Offset from the checked leaf to the setup sequence, then its exact bytes.
# The final CALL/BL/JAL is decoded separately in each linked image.
SITES = {
    "arm64": (
        # Point recovery
        (-3396, "e0830291e1030191e2031caa63820091"),
        # Point addition
        (-2616, "e0830491e1030591e2031caae3830691"),
        (-2516, "e0030591e1830591e2031caae3030291"),
        (-2416, "e0830591e1030691e2031caae3030591"),
        (-2316, "e0830391e1030491e2031caae3030691"),
        (-2236, "e0030491e1830491e2031caae3830391"),
        # Point doubling
        (-1628, "e0830191e1030191e2031caae3030291"),
    ),
    "riscv64": (
        # Point recovery
        (-3366, "08118c006e8693860402"),
        # Point addition
        (-2642, "08128c026e861413"),
        (-2582, "88028c126e861401"),
        (-2522, "88120c036e869402"),
        (-2462, "88110c026e861403"),
        (-2414, "08020c126e869411"),
        # Point doubling
        (-1946, "88108c006e861401"),
    ),
    "x86_64": (
        # Point recovery
        (-4347, "488dbc24a0000000488d7424404c89fa488d4b20"),
        # Point addition
        (-3272, "488dbc2420010000488db424400100004c89fa488d8c24a0010000"),
        (-3118, "488dbc2440010000488db424600100004c89fa488d8c2480000000"),
        (-2968, "488dbc2460010000488db424800100004c89fa488d8c2440010000"),
        (-2813, "488dbc24e0000000488db424000100004c89fa488d8c2480010000"),
        (-2690, "488dbc2400010000488db424200100004c89fa488d8c24e0000000"),
        # Point doubling
        (-1818, "488d7c2460488d7424404c89fa488d8c2480000000"),
    ),
}


def validate(isa, prefix):
    for offset, expected in SITES[isa]:
        start = len(prefix) + offset
        setup = bytes.fromhex(expected)
        require(start >= 0 and prefix[start:start + len(setup)] == setup,
                f"{isa}: modular subtraction arguments differ at leaf {offset:+d}")
        require(decode_call(isa, prefix, start + len(setup)) == len(prefix),
                f"{isa}: modular subtraction target differs at leaf {offset:+d}")
    return len(SITES[isa])


def check(path, platform, isa, address):
    size = -SITES[isa][0][0]
    if platform == "linux":
        code = elf_executable_bytes(path, address - size, size)
    else:
        extract = pe_code_at if platform == "windows" else macho_code_at
        code = extract(path, isa, address - size, size, leaf="crypto_secp256k1_mod_sub")
    return validate(isa, code)
