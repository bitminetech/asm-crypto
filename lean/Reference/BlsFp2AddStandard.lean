import Reference.BlsFp2Add
import Reference.BlsFp6MulEthLib
import EthLib.Cryptography.Bls.Fp2

namespace Crypto.BlsFp2AddStandard

open Crypto.BlsFp2Add (Element)
open Crypto.BlsFp6Mul (toFp fromFp)
open EthLib.Base.ByteOrder (ofLE)
open EthLib.Cryptography.Bls (Fp2)

/-- Interpret the two consecutive portable coefficients as Montgomery limbs. -/
def toFp2 (a : Element) : Fp2 :=
  ⟨toFp (ofLE a.c0), toFp (ofLE a.c1)⟩

/-- The pinned EthLib Fp2 operation, projected to canonical Montgomery limbs. -/
def ethlibReference (a b : Element) : Nat × Nat :=
  let r := EthLib.Cryptography.Fp2.add (toFp2 a) (toFp2 b)
  (fromFp r.c0, fromFp r.c1)

end Crypto.BlsFp2AddStandard
