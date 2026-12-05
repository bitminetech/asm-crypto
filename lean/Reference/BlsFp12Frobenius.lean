import Reference.BlsFp12Mul

namespace Crypto.BlsFp12Frobenius

open Crypto.BlsFp12Conjugate (Element Value)
open Crypto.BlsFp12Mul (toFp12 fromFp12)
open EthLib.Cryptography.Bls (Fp12)

/-- The p-power map on a little-endian Montgomery Fp12 element. -/
def reference (a : Element) : Value := fromFp12 (Fp12.frobenius (toFp12 a))

end Crypto.BlsFp12Frobenius
