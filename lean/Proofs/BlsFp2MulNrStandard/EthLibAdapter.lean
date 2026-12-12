import Reference.BlsFp2MulNrStandard
import Proofs.BlsFpSub.EthLibAdapter
import Proofs.BlsFpAdd.EthLibAdapter

namespace Crypto.BlsFp2MulNrStandard

open Crypto.BlsFp2Add (Element)
open Crypto.BlsFpNeg (modulus)
open Crypto.BlsFpMul (radixInverse)
open EthLib.Base.ByteOrder (ofLE)

theorem ethlib_agreement (a : Element)
    (ha0 : ofLE a.c0 < modulus) (ha1 : ofLE a.c1 < modulus) :
    ethlibReference a = Crypto.BlsFp2MulNr.reference a := by
  exact Prod.ext
    (Crypto.BlsFpSub.ethlib_agreement a.c0 a.c1 ha0 ha1)
    (Crypto.BlsFpAdd.ethlib_agreement a.c0 a.c1 ha0 ha1)

theorem canonical_ethlib (a : Element)
    (ha0 : ofLE a.c0 < modulus) (ha1 : ofLE a.c1 < modulus) :
    (ethlibReference a).1 < modulus ∧ (ethlibReference a).2 < modulus := by
  rw [ethlib_agreement a ha0 ha1]
  exact ⟨Nat.mod_lt _ (by decide), Nat.mod_lt _ (by decide)⟩

def decodeCoefficient (n : Nat) : ZMod modulus := (n : ZMod modulus) * radixInverse

def decode (a : Nat × Nat) : ZMod modulus × ZMod modulus :=
  (decodeCoefficient a.1, decodeCoefficient a.2)

theorem decoded_ethlib_agreement (a : Element)
    (ha0 : ofLE a.c0 < modulus) (ha1 : ofLE a.c1 < modulus) :
    decode (ethlibReference a) =
      (decodeCoefficient (ofLE a.c0) - decodeCoefficient (ofLE a.c1),
       decodeCoefficient (ofLE a.c0) + decodeCoefficient (ofLE a.c1)) := by
  rw [ethlib_agreement a ha0 ha1]
  apply Prod.ext
  · simp only [decode, Crypto.BlsFp2MulNr.reference, decodeCoefficient, ZMod.natCast_mod,
      Nat.cast_sub (show ofLE a.c1 ≤ ofLE a.c0 + modulus by omega), Nat.cast_add,
      ZMod.natCast_self, add_zero, sub_mul]
  · simp only [decode, Crypto.BlsFp2MulNr.reference, decodeCoefficient, ZMod.natCast_mod,
      Nat.cast_add, add_mul]

#print axioms ethlib_agreement
#print axioms canonical_ethlib
#print axioms decoded_ethlib_agreement

end Crypto.BlsFp2MulNrStandard
