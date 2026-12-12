import Reference.BlsFp2MulNr
import Reference.BlsFp2SubStandard

namespace Crypto.BlsFp2MulNrStandard

open Crypto.BlsFp2Add (Element)
open Crypto.BlsFp2SubStandard (toFp2)
open Crypto.BlsFp6Mul (fromFp)

/-- The pinned EthLib Fp2 operation, projected to canonical Montgomery limbs. -/
def ethlibReference (a : Element) : Nat × Nat :=
  let r := EthLib.Cryptography.Bls.Fp2.mulByOnePlusI (toFp2 a)
  (fromFp r.c0, fromFp r.c1)

end Crypto.BlsFp2MulNrStandard
