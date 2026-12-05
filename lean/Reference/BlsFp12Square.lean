import Reference.BlsFp12Mul

namespace Crypto.BlsFp12Square

open Crypto.BlsFp12Conjugate (Element Value)
open Crypto.BlsFp12Mul (toFp12 fromFp12)
open EthLib.Cryptography.Bls (Fp12)

/-- Square the two decoded little-endian Montgomery coefficients using EthLib. -/
def reference (a : Element) : Value := fromFp12 (Fp12.square (toFp12 a))

end Crypto.BlsFp12Square
