import Reference.BlsFp2MulFpStandard
import Proofs.BlsFpPow.Storage

namespace Crypto.BlsFp2MulFpStandard

open Crypto.BlsFp2Add (Element)
open Crypto.BlsFp2SubStandard (toFp2)
open Crypto.BlsFpNeg (FieldElement modulus)
open Crypto.BlsFpMul (radixInverse referenceValue)
open Crypto.BlsFp6Mul (fromFp toFp)
open EthLib.Base.ByteOrder (ofLE)
open EthLib.Cryptography.Bls (Fp)

open private fp_sub fp_add fromFp_canonical from Proofs.BlsFp6Mul.EthLibAdapter in
theorem ethlib_agreement (a : Element) (k : FieldElement)
    (ha0 : ofLE a.c0 < modulus) (ha1 : ofLE a.c1 < modulus) (hk : ofLE k < modulus) :
    ethlibReference a k = Crypto.BlsFp2MulFp.reference a k := by
  change (fromFp (toFp (ofLE a.c0) * toFp (ofLE k) - toFp (ofLE a.c1) * (0 : Fp)),
    fromFp (toFp (ofLE a.c0) * (0 : Fp) + toFp (ofLE a.c1) * toFp (ofLE k))) = _
  have rawZero : fromFp (0 : Fp) = 0 := by decide +kernel
  have mulZero (x : Fp) : fromFp (x * (0 : Fp)) = 0 := by
    rw [BlsFpPow.encoded_product, rawZero]
    simp [referenceValue]
  rw [fp_sub, fp_add, mulZero, mulZero, Crypto.BlsFp2Mul.subtract, Nat.sub_zero,
    Nat.zero_add, Nat.add_mod_right, Nat.mod_eq_of_lt (fromFp_canonical _),
    Nat.mod_eq_of_lt (fromFp_canonical _)]
  simp only [BlsFp2MulFp.reference, BlsFpPow.encoded_product,
    BlsFpPow.encoded_input _ ha0, BlsFpPow.encoded_input _ ha1, BlsFpPow.encoded_input _ hk]

theorem canonical_ethlib (a : Element) (k : FieldElement) :
    (ethlibReference a k).1 < modulus ∧ (ethlibReference a k).2 < modulus := by
  exact ⟨(EthLib.Cryptography.Fp2.mul (toFp2 a)
    (EthLib.Cryptography.Fp2.ofFp (toFp (ofLE k)))).c0.lt,
    (EthLib.Cryptography.Fp2.mul (toFp2 a)
    (EthLib.Cryptography.Fp2.ofFp (toFp (ofLE k)))).c1.lt⟩

def decodeCoefficient (n : Nat) : ZMod modulus := (n : ZMod modulus) * radixInverse

def decode (a : Nat × Nat) : ZMod modulus × ZMod modulus :=
  (decodeCoefficient a.1, decodeCoefficient a.2)

theorem decoded_product (a k : Nat) :
    decodeCoefficient (referenceValue a k) = decodeCoefficient a * decodeCoefficient k := by
  simp only [decodeCoefficient, referenceValue, ZMod.natCast_mod, Nat.cast_mul]
  ring

theorem decoded_ethlib_agreement (a : Element) (k : FieldElement)
    (ha0 : ofLE a.c0 < modulus) (ha1 : ofLE a.c1 < modulus) (hk : ofLE k < modulus) :
    decode (ethlibReference a k) =
      (decodeCoefficient (ofLE a.c0) * decodeCoefficient (ofLE k),
       decodeCoefficient (ofLE a.c1) * decodeCoefficient (ofLE k)) := by
  rw [ethlib_agreement a k ha0 ha1 hk]
  exact Prod.ext (decoded_product _ _) (decoded_product _ _)

#print axioms ethlib_agreement
#print axioms canonical_ethlib
#print axioms decoded_ethlib_agreement

end Crypto.BlsFp2MulFpStandard
