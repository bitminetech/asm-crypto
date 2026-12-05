import Reference.BlsFp12CyclotomicPow

set_option autoImplicit false

namespace Crypto.BlsFp12CyclotomicPow

open Crypto.BlsFp12Conjugate (Value)
open Crypto.BlsFp12Mul (fromFp12)
open Crypto.BlsFpNeg (modulus)
open EthLib.Cryptography.Bls (Fp12)

def oneValue : Value :=
  (((2 ^ 384 % modulus, 0), (0, 0), (0, 0)), ((0, 0), (0, 0), (0, 0)))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
theorem montgomery_one : fromFp12 (1 : Fp12) = oneValue := by
  decide +kernel

end Crypto.BlsFp12CyclotomicPow
