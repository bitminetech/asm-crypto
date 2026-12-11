import Reference.BlsFp6Neg
import Reference.BlsFp2NegStandard
import EthLib.Cryptography.Bls.Fp6

namespace Crypto.BlsFp6NegStandard

open Crypto.BlsFp6Neg (Element Value)
open Crypto.BlsFp2NegStandard (toFp fromFp)
open EthLib.Base.ByteOrder (ofLE)
open EthLib.Cryptography.Bls (Fp6 Fp2)

def decodeCoefficient (a : Crypto.BlsFp2Add.Element) : Fp2 :=
  ⟨toFp (ofLE a.c0), toFp (ofLE a.c1)⟩

def representative (a : Fp2) : Nat × Nat := (fromFp a.c0, fromFp a.c1)

/-- Evaluate the pinned EthLib operation on the input Montgomery representatives. -/
def ethlibReference (a : Element) : Value :=
  let result := Fp6.neg ⟨decodeCoefficient a.c0, decodeCoefficient a.c1, decodeCoefficient a.c2⟩
  (representative result.c0, representative result.c1, representative result.c2)

end Crypto.BlsFp6NegStandard
