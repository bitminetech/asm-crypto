"""Bind the four argument producers and call target at every secp256k1 exponentiation site."""
from check_arm64_artifacts import require
from check_kzg_fr_mul_linked_images import elf_executable_bytes
from check_x25519_add_linked_images import macho_code_at, pe_code_at
from check_x25519_invert_linked_images import decode_call


# Offset from the checked leaf to the setup sequence, then its exact bytes.
# The final CALL/BL/JAL is decoded separately in each linked image.
SITES = {
    "arm64": (
        # Signing
        (-3740, "e0a30d9141ab0010e2031aaae3230e91"),
        # Verification
        (-2884, "e0830b9181900010e2031aaae3030a91"),
        # Point recovery
        (-2332, "e0830091417e0010e2031caae3030191"),
        # Affine conversion
        (-100, "8002019181370010e20315aae3030091"),
    ),
    "riscv64": (
        # Signing
        (-5168, "a81697250000938565ce66863407"),
        # Verification
        (-2750, "8815971500009385453766861405"),
        # Point recovery
        (-1878, "0810971500009385c5fe6e869400"),
        # Affine conversion
        (-90, "13050904971500009385e58c56868a86"),
    ),
    "x86_64": (
        # Signing
        (-5210, "488dbc2468030000488d35931b00004c89fa488d8c2488030000"),
        # Verification
        (-3961, "488dbc24e0020000488d35b21600004c89fa488d8c2480020000"),
        # Point recovery
        (-3265, "488d7c2420488d35dd1300004c89fa488d4c2440"),
        # Affine conversion
        (-103, "488d7d40488d35640700004c89fa4889e1"),
    ),
}


def validate(isa, prefix):
    for offset, expected in SITES[isa]:
        start = len(prefix) + offset
        setup = bytes.fromhex(expected)
        require(start >= 0 and prefix[start:start + len(setup)] == setup,
                f"{isa}: modular exponentiation arguments differ at leaf {offset:+d}")
        require(decode_call(isa, prefix, start + len(setup)) == len(prefix),
                f"{isa}: modular exponentiation target differs at leaf {offset:+d}")
    return len(SITES[isa])


def check(path, platform, isa, address):
    size = -SITES[isa][0][0]
    if platform == "linux":
        code = elf_executable_bytes(path, address - size, size)
    else:
        extract = pe_code_at if platform == "windows" else macho_code_at
        code = extract(path, isa, address - size, size, leaf="crypto_secp256k1_mod_pow")
    return validate(isa, code)
