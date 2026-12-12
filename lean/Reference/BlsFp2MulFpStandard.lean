import Reference.BlsFp2MulFp
import Reference.BlsFp2SubStandard

namespace Crypto.BlsFp2MulFpStandard

open Crypto.BlsFp2Add (Element)
open Crypto.BlsFp2SubStandard (toFp2)
open Crypto.BlsFpNeg (FieldElement)
open Crypto.BlsFp6Mul (fromFp toFp)
open EthLib.Base.ByteOrder (ofLE)
open EthLib.Cryptography (Fp2)

/-- The pinned EthLib product with the base-field embedding, stored as Montgomery residues. -/
def ethlibReference (a : Element) (k : FieldElement) : Nat × Nat :=
  let r := Fp2.mul (toFp2 a) (Fp2.ofFp (toFp (ofLE k)))
  (fromFp r.c0, fromFp r.c1)

end Crypto.BlsFp2MulFpStandard
