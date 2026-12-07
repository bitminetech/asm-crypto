import Reference.BlsFp12Inverse

namespace Crypto.BlsFp12Inverse

open Crypto.BlsFp12Conjugate (Element)
open Crypto.BlsFp12Mul (toFp12)
open Crypto.BlsFp6Mul (fromFp6)
open EthLib.Cryptography.Bls (Fp6)

/-- The eight native child calls compute the two squares, the norm, its
inverse, and the separately signed products for the two output halves. -/
theorem reference_formula (a : Element) :
    let x := (toFp12 a).c0
    let y := (toFp12 a).c1
    let inverseNorm := Fp6.inverse (x * x - (y * y).mulByV)
    reference a = (fromFp6 (x * inverseNorm), fromFp6 (-(y * inverseNorm))) :=
  rfl

end Crypto.BlsFp12Inverse
