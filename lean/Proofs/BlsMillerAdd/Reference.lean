import Reference.BlsMillerAdd
import Proofs.BlsMiller.Line

set_option autoImplicit false
namespace Crypto.BlsMillerAdd

open BlsMiller (apply_product)
open EthLib.Cryptography.Bls (Fp Fp2 Fp12 G2 millerAdd)

theorem ethlib (t : G2) (xq yq : Fp2) (xp yp : Fp) (f : Fp12) :
    ((chord t xq yq xp yp).next, f * (chord t xq yq xp yp).line) =
      millerAdd t xq yq xp yp f := by
  rw [← apply_product]; rfl

#print axioms ethlib

end Crypto.BlsMillerAdd
