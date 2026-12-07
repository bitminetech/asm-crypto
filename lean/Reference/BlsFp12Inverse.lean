import Reference.BlsFp12Mul
import Reference.BlsFp6Inverse

namespace Crypto.BlsFp12Inverse

open Crypto.BlsFp12Conjugate (Element Value)
open Crypto.BlsFp12Mul (toFp12 fromFp12)
open EthLib.Cryptography.Bls (Fp12)

/-- Interpret both halves as canonical Montgomery Fp6 coefficients and apply
the pinned EthLib inversion, including its result on zero. -/
def reference (a : Element) : Value := fromFp12 (Fp12.inverse (toFp12 a))

end Crypto.BlsFp12Inverse
