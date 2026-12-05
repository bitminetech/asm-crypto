import Reference.BlsFp12Mul
import EthLib.Cryptography.Proofs.Bls.Fp12

namespace Crypto.BlsFp12CyclotomicPow

open Crypto.BlsFp12Conjugate (Element Value)
open Crypto.BlsFp12Mul (toFp12 fromFp12)
open EthLib.Cryptography.Bls (Fp12)

/-- The ordinary power in the pinned EthLib field, with an unsigned 64-bit exponent. -/
def reference (base : Element) (exponent : BitVec 64) : Value :=
  fromFp12 (toFp12 base ^ exponent.toNat)

end Crypto.BlsFp12CyclotomicPow
