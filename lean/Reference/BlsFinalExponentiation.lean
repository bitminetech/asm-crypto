import Reference.BlsFp12Mul
import EthLib.Cryptography.Bls.Pairing

namespace Crypto.BlsFinalExponentiation

open Crypto.BlsFp12Conjugate (Element Value)
open Crypto.BlsFp12Mul (fromFp12 toFp12)

/-- Apply the pinned pairing reference to all Fp12 inputs, including zero. -/
def reference (f : Element) : Value :=
  fromFp12 (EthLib.Cryptography.Bls.finalExponentiation (toFp12 f))

end Crypto.BlsFinalExponentiation
