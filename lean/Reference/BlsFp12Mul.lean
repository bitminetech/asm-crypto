import EthLib.Cryptography.Bls.Fp12
import Reference.BlsFp6MulEthLib
import Reference.BlsFp12Conjugate

namespace Crypto.BlsFp12Mul

open Crypto.BlsFp12Conjugate (Element Value)
open Crypto.BlsFp6Mul (toFp6 fromFp6)
open EthLib.Cryptography.Bls (Fp12)

def toFp12 (a : Element) : Fp12 := ⟨toFp6 a.c0, toFp6 a.c1⟩

def fromFp12 (a : Fp12) : Value := (fromFp6 a.c0, fromFp6 a.c1)

/-- Decode the two little-endian Montgomery Fp6 coefficients and run the pinned
    EthLib quadratic-extension multiplication. -/
def reference (a b : Element) : Value := fromFp12 (Fp12.mul (toFp12 a) (toFp12 b))

end Crypto.BlsFp12Mul
