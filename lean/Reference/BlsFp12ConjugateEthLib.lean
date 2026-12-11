import Reference.BlsFp12Mul

namespace Crypto.BlsFp12Conjugate

open Crypto.BlsFp12Mul (toFp12 fromFp12)
open EthLib.Cryptography.Bls (Fp12)

def ethlibReference (a : Element) : Value :=
  fromFp12 (Fp12.conjugate (toFp12 a))

end Crypto.BlsFp12Conjugate
