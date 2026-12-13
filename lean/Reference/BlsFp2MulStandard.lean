import Reference.BlsFp2Mul
import Reference.BlsFp6MulEthLib

namespace Crypto.BlsFp2MulStandard

open Crypto.BlsFp2Add (Element)
open Crypto.BlsFp6Mul (fromFp2 toFp2)
open EthLib.Base.ByteOrder (ofLE)
open EthLib.Cryptography (Fp2)

/-- The pinned EthLib operation on canonical Montgomery coefficients. -/
def ethlibReference (a b : Element) : Nat × Nat :=
  fromFp2 (Fp2.mul (toFp2 (ofLE a.c0, ofLE a.c1)) (toFp2 (ofLE b.c0, ofLE b.c1)))

end Crypto.BlsFp2MulStandard
