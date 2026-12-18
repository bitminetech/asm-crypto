import Reference.BlsMiller

set_option autoImplicit false
namespace Crypto.BlsMillerDouble

open BlsMiller (G1Xy Result Step)
open EthLib.Cryptography (BaseField Fp2)
open EthLib.Cryptography.Bls (Fp G2)

/-- The caller squares its accumulator before multiplying by this line. -/
def tangent (t : G2) (xp yp : Fp) : Step :=
  let two := Fp2.ofFp (BaseField.ofNat 2 : Fp)
  let three := Fp2.ofFp (BaseField.ofNat 3 : Fp)
  let xx := t.x * t.x
  let zz := t.z * t.z
  ⟨three * xx * t.x - two * (t.y * t.y), -(three * xx * zz * Fp2.ofFp xp),
    two * t.y * zz * t.z * Fp2.ofFp yp, t.double⟩

def reference (t : BlsG2Neg.Point) (p : G1Xy) : Result :=
  (tangent (BlsG2Double.decode t) p.decode.1 p.decode.2).native

end Crypto.BlsMillerDouble
