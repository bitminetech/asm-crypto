import Proofs.BlsFpPow.Storage

namespace Crypto.BlsFpMul

open Crypto.BlsFp6Mul (fromFp toFp fromFp_toFp)
open Crypto.BlsFpNeg (FieldElement modulus)
open EthLib.Base.ByteOrder (ofLE toLE)

/-- The actual pinned EthLib field multiplication on Montgomery-encoded bytes. -/
def ethlibBytes (a b : FieldElement) : FieldElement :=
  toLE 48 (fromFp (toFp (ofLE a) * toFp (ofLE b)))

theorem ethlib_agreement (a b : FieldElement)
    (ha : ofLE a < modulus) (hb : ofLE b < modulus) :
    ethlibBytes a b = referenceBytes a b := by
  unfold ethlibBytes referenceBytes
  rw [Crypto.BlsFpPow.encoded_product, fromFp_toFp, fromFp_toFp,
    Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]

end Crypto.BlsFpMul
