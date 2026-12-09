import Proofs.BlsFpNeg.Limbs
import Proofs.BlsFp6Mul.EthLibAdapter

namespace Crypto.BlsFpNeg

open Crypto.BlsFp6Mul (toFp fromFp fromFp_toFp)
open EthLib.Base.ByteOrder (ofLE)
open EthLib.Cryptography.Bls (Fp)
open EthLib.Cryptography.Montgomery (Limbs subLimbs_spec)

/-- EthLib negates the canonical Montgomery representative directly. -/
def ethlibReference (a : FieldElement) : Nat :=
  fromFp (-toFp (ofLE a))

theorem ethlib_agreement (a : FieldElement) (ha : ofLE a < modulus) :
    ethlibReference a = reference a := by
  have neg (x : Fp) : fromFp (-x) = (modulus - fromFp x) % modulus := by
    change Limbs.val (EthLib.Cryptography.Montgomery.subLimbs Fp.params
      (EthLib.Cryptography.Montgomery.zero).limbs x.limbs) = _
    rw [subLimbs_spec Fp.params (EthLib.Cryptography.Montgomery.zero).lt x.lt]
    simp [EthLib.Cryptography.Montgomery.zero, EthLib.Cryptography.Montgomery.Limbs.val_pack,
      EthLib.Cryptography.Montgomery.zero_spec, fromFp, modulus, Fp.params, Fp.modulus]
  rw [ethlibReference, neg, fromFp_toFp, Nat.mod_eq_of_lt ha, reference]

theorem negateWords_ethlib (a : Words) (ha : a.value < modulus) :
    (negateWords a).value = ethlibReference a.bytes := by
  rw [ethlib_agreement a.bytes (by simpa [ofLE_words] using ha)]
  have h := negateWords_reference a ha
  simpa [Result, ofLE_words] using h

#print axioms ethlib_agreement
#print axioms negateWords_ethlib
end Crypto.BlsFpNeg
