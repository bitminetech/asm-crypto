from check_modular_add_linked_images import ROOT, check_leaf

IMAGE = "lean/Models/ModularSubImage.lean"
ROUTINES = {"p256": "crypto_p256_mod_sub", "secp256k1": "crypto_secp256k1_mod_sub"}


def check(build, nm="llvm-nm", root=ROOT, *, kind):
    if kind == "secp256k1":
        image = "lean/Models/Secp256k1ModSubImage.lean"
        baseline = check_leaf(build, nm, root, kind=kind, image=image, leaf=ROUTINES[kind])
        accelerated = check_leaf(build, nm, root, kind=kind, image=image, leaf=ROUTINES[kind], accelerated=True)
        return {**baseline, **{f"{name}-sha": value for name, value in accelerated.items()}}
    return check_leaf(build, nm, root, kind=kind, image=IMAGE, leaf=ROUTINES[kind])
