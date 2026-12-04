from check_modular_add_linked_images import ROOT, check_leaf

IMAGE = "lean/Models/ModularSubImage.lean"
ROUTINES = {"p256": "crypto_p256_mod_sub", "secp256k1": "crypto_secp256k1_mod_sub"}


def check(build, nm="llvm-nm", root=ROOT, *, kind):
    return check_leaf(build, nm, root, kind=kind, image=IMAGE, leaf=ROUTINES[kind])
