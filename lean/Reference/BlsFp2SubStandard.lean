import Reference.BlsFp2Add
import Reference.BlsFpSub
import Reference.BlsFp6MulEthLib
import EthLib.Cryptography.Bls.Fp2

namespace Crypto.BlsFp2SubStandard

open Crypto.BlsFp2Add (Element)
open Crypto.BlsFp6Mul (toFp fromFp)
open EthLib.Base.ByteOrder (ofLE)
open EthLib.Cryptography.Bls (Fp2)

/-- Interpret the two consecutive portable coefficients as Montgomery limbs. -/
def toFp2 (a : Element) : Fp2 :=
  ⟨toFp (ofLE a.c0), toFp (ofLE a.c1)⟩

def reference (a b : Element) : Nat × Nat :=
  (Crypto.BlsFpSub.reference a.c0 b.c0, Crypto.BlsFpSub.reference a.c1 b.c1)

/-- The pinned EthLib Fp2 operation, projected to canonical Montgomery limbs. -/
def ethlibReference (a b : Element) : Nat × Nat :=
  let r := EthLib.Cryptography.Fp2.sub (toFp2 a) (toFp2 b)
  (fromFp r.c0, fromFp r.c1)

end Crypto.BlsFp2SubStandard
