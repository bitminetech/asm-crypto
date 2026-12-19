import Reference.KzgVerifyImpl
import Reference.KzgFrCanonical
import Reference.KzgFrNeg

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 2800000

namespace Crypto.Kzg.VerifyImpl

open EthLib.Base.ByteOrder (ofLE ofLE_toLE)
open EthLib.Cryptography (Montgomery)
open EthLib.Cryptography.Bls (Fr)
open Crypto.Kzg.FrInverse (decode decodeValue)
open Crypto.Kzg.FrMul (radixInverse)
open Crypto.KzgFrNeg (FieldElement)

theorem multiply_inverse (k : Nat) :
    decodeValue k = Fr.ofNat k * Fr.ofNat radixInverse := by
  apply Fr.val_injective
  rw [decodeValue,Fr.val_ofNat,Fr.val_mul,Fr.val_ofNat,Fr.val_ofNat,
    FrInverse.modulus_agrees,Nat.mod_mod,← Nat.mul_mod]

theorem negated {w t : FieldElement} (neg : KzgFrNeg.Result w t) :
    decode t = -decode w := by
  unfold decode
  rw [neg,KzgFrNeg.reference,multiply_inverse,multiply_inverse]
  have raw (a : Fr) : Fr.ofNat a.val = a := Fr.val_injective (Fr.val_ofNat_of_lt (Fr.val_lt a))
  rw [raw]
  apply Montgomery.toZMod_injective
  rw [Montgomery.toZMod_mul, Montgomery.toZMod_neg, Montgomery.toZMod_neg,
    Montgomery.toZMod_mul, neg_mul]

theorem scalar {w t : FieldElement} (neg : KzgFrNeg.Result w t) :
    ofLE (FrCanonical.referenceBytes t) = (-decode w).val := by
  rw [FrCanonical.referenceBytes,ofLE_toLE,negated neg]
  exact Nat.mod_eq_of_lt (Nat.lt_trans (Fr.val_lt _) (by decide +kernel))

#print axioms multiply_inverse
#print axioms negated
#print axioms scalar

end Crypto.Kzg.VerifyImpl
