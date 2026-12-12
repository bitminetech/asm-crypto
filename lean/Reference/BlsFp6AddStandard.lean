import Reference.BlsFp6Add
import Reference.BlsFp2AddStandard
import EthLib.Cryptography.Bls.Fp6

namespace Crypto.BlsFp6AddStandard

open Crypto.BlsFp6Add (Element Value)
open Crypto.BlsFp2AddStandard (toFp2)
open Crypto.BlsFp6Mul (fromFp)
open EthLib.Cryptography.Bls (Fp6 Fp2)

def toFp6 (a : Element) : Fp6 :=
  ⟨toFp2 a.c0, toFp2 a.c1, toFp2 a.c2⟩

def representative (a : Fp2) : Nat × Nat := (fromFp a.c0, fromFp a.c1)

/-- The pinned EthLib Fp6 operation, projected to canonical Montgomery limbs. -/
def ethlibReference (a b : Element) : Value :=
  let r := Fp6.add (toFp6 a) (toFp6 b)
  (representative r.c0, representative r.c1, representative r.c2)

end Crypto.BlsFp6AddStandard
