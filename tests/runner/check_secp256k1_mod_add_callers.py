"""Bind the four argument producers and call target at every secp256k1 addition site."""
from check_arm64_artifacts import require
from check_kzg_fr_mul_linked_images import elf_executable_bytes
from check_x25519_add_linked_images import macho_code_at, pe_code_at
from check_x25519_invert_linked_images import decode_call


# Offset from the checked leaf to the setup sequence, then its exact bytes.
# The final CALL/BL/JAL is decoded separately in each linked image.
SITES = {
    "arm64": (
        # Signing
        (-4932, "e0230d91e1a30d91e2031aaae3a30c91"),
        # Point recovery
        (-3504, "e0830191a17c0010e2031caae3830091"),
        # Point addition
        (-2600, "e0030091e1830091e2031caae3830491"),
        (-2580, "e0830191e1030291e2031caae3030591"),
        (-2540, "e0030391e1830391e2031caae3030591"),
        (-2500, "e0830091e1030191e2031caae3030591"),
        (-2480, "e0030291e1830291e2031caae3830591"),
        (-2440, "e0830391e1030491e2031caae3830591"),
        (-2400, "e0030091e1030191e2031caae3830591"),
        (-2380, "e0830191e1830291e2031caae3030691"),
        (-2340, "e0030391e1030491e2031caae3030691"),
        (-2300, "e0030391e1030391e2031caae3830591"),
        (-2280, "e0830591e1030391e2031caae3030091"),
        (-2240, "e0830391e1030491e2031caae3830691"),
        (-2080, "e0830391e1030691e2031caae3830091"),
        (-2020, "e0830691e1030391e2031caae3030191"),
        # Point doubling
        (-1752, "e0830191e1830191e2031caae3030491"),
        (-1732, "e0030491e1030491e2031caae3030291"),
        (-1712, "e0030291e1030291e2031caae3030491"),
        (-1612, "e0830191e1830291e2031caae3830391"),
        (-1572, "e0830291e1830291e2031caae3030291"),
        (-1552, "e0030291e1830291e2031caae3030191"),
        (-1492, "e0030391e1830391e2031caae3830291"),
        (-1432, "e0030391e1030391e2031caae3830191"),
    ),
    "riscv64": (
        # Signing
        (-6584, "a806ac1666863416"),
        # Point recovery
        (-3288, "8810971500009385e5fb6e861410"),
        # Point addition
        (-2450, "0a850c106e861412"),
        (-2438, "88100c016e869402"),
        (-2414, "88018c116e869402"),
        (-2390, "08108c006e869402"),
        (-2378, "08010c116e869412"),
        (-2354, "88110c026e869412"),
        (-2330, "0a858c006e869412"),
        (-2318, "88100c116e861403"),
        (-2294, "88010c026e861403"),
        (-2270, "88018c016e869412"),
        (-2258, "88128c016e868a86"),
        (-2234, "88110c026e861413"),
        (-2138, "88110c036e861410"),
        (-2102, "08138c016e869400"),
        # Point doubling
        (-1838, "88108c106e861402"),
        (-1826, "08020c026e861401"),
        (-1814, "08010c016e861402"),
        (-1754, "88100c116e869411"),
        (-1730, "08110c116e861401"),
        (-1718, "08010c116e869400"),
        (-1682, "88018c116e861411"),
        (-1646, "88018c016e869410"),
    ),
    "x86_64": (
        # Signing
        (-6522, "488dbc2448030000488db424680300004c89fa488d8c2428030000"),
        # Point recovery
        (-4538, "488d7c2460488d35b61300004c89fa488d4c2420"),
        # Point addition
        (-3278, "488d3c24488d7424204c89fa488d8c2420010000"),
        (-3253, "488d7c2460488db424800000004c89fa488d8c2440010000"),
        (-3192, "488dbc24c0000000488db424e00000004c89fa488d8c2440010000"),
        (-3128, "488d7c2420488d7424404c89fa488d8c2440010000"),
        (-3102, "488dbc2480000000488db424a00000004c89fa488d8c2460010000"),
        (-3038, "488dbc24e0000000488db424000100004c89fa488d8c2460010000"),
        (-2974, "488d3c24488d7424404c89fa488d8c2460010000"),
        (-2949, "488d7c2460488db424a00000004c89fa488d8c2480010000"),
        (-2888, "488dbc24c0000000488db424000100004c89fa488d8c2480010000"),
        (-2824, "488dbc24c0000000488db424c00000004c89fa488d8c2460010000"),
        (-2792, "488dbc2460010000488db424c00000004c89fa488d8c2480000000"),
        (-2733, "488dbc24e0000000488db424000100004c89fa488d8c24a0010000"),
        (-2482, "488dbc24e0000000488db424800100004c89fa488d8c24a0000000"),
        (-2386, "488dbc24a0010000488db424c00000004c89fa488d8c24e0000000"),
        # Point doubling
        (-2029, "488d7c2460488d7424604c89fa488d8c2400010000"),
        (-2003, "488dbc2400010000488db424000100004c89fa488d8c2480000000"),
        (-1971, "488dbc2480000000488db424800000004c89fa488d8c2400010000"),
        (-1828, "488d7c2460488db424a00000004c89fa488d8c24e0000000"),
        (-1767, "488dbc24a0000000488db424a00000004c89fa488d8c2480000000"),
        (-1735, "488dbc2480000000488db424a00000004c89fa488d4c2440"),
        (-1654, "488dbc24c0000000488db424e00000004c89fa488d8c24a0000000"),
        (-1568, "488dbc24c0000000488db424c00000004c89fa488d8c2480000000"),
    ),
}


def validate(isa, prefix):
    for offset, expected in SITES[isa]:
        start = len(prefix) + offset
        setup = bytes.fromhex(expected)
        require(start >= 0 and prefix[start:start + len(setup)] == setup,
                f"{isa}: modular addition arguments differ at leaf {offset:+d}")
        require(decode_call(isa, prefix, start + len(setup)) == len(prefix),
                f"{isa}: modular addition target differs at leaf {offset:+d}")
    return len(SITES[isa])


def check(path, platform, isa, address):
    size = -SITES[isa][0][0]
    if platform == "linux":
        code = elf_executable_bytes(path, address - size, size)
    else:
        extract = pe_code_at if platform == "windows" else macho_code_at
        code = extract(path, isa, address - size, size, leaf="crypto_secp256k1_mod_add")
    return validate(isa, code)
