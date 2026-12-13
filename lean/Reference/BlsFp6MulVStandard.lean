import Reference.BlsFp6MulEthLib

namespace Crypto.BlsFp6MulVStandard

open Crypto.BlsFp6Neg (Element Value)
open Crypto.BlsFp6Mul (fromFp6 toFp6)
open EthLib.Cryptography.Bls (Fp6)

/-- The pinned EthLib operation with canonical Montgomery coefficients at the ABI. -/
def ethlibReference (a : Element) : Value :=
  fromFp6 (Fp6.mulByV (toFp6 a))

end Crypto.BlsFp6MulVStandard
