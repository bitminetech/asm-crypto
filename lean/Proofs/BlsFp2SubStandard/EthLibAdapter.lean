import Reference.BlsFp2SubStandard
import Proofs.BlsFpSub.EthLibAdapter

namespace Crypto.BlsFp2SubStandard

open Crypto.BlsFp2Add (Element)
open Crypto.BlsFpNeg (modulus)
open EthLib.Base.ByteOrder (ofLE)

theorem ethlib_agreement (a b : Element)
    (ha0 : ofLE a.c0 < modulus) (ha1 : ofLE a.c1 < modulus)
    (hb0 : ofLE b.c0 < modulus) (hb1 : ofLE b.c1 < modulus) :
    ethlibReference a b = Crypto.BlsFp2SubStandard.reference a b := by
  exact Prod.ext
    (Crypto.BlsFpSub.ethlib_agreement a.c0 b.c0 ha0 hb0)
    (Crypto.BlsFpSub.ethlib_agreement a.c1 b.c1 ha1 hb1)

end Crypto.BlsFp2SubStandard

namespace Crypto.BlsFp2SubStandard

open Crypto.BlsFp2Add (Element)
open Crypto.BlsFpNeg (modulus)
open Crypto.BlsFpMul (radixInverse)
open EthLib.Base.ByteOrder (ofLE)

def decodeCoefficient (n : Nat) : ZMod modulus := (n : ZMod modulus) * radixInverse

def decode (a : Nat × Nat) : ZMod modulus × ZMod modulus :=
  (decodeCoefficient a.1, decodeCoefficient a.2)

private theorem decode_sub (x y : Nat) (hy : y < modulus) :
    decodeCoefficient ((x + modulus - y) % modulus) = decodeCoefficient x - decodeCoefficient y := by
  simp only [decodeCoefficient, ZMod.natCast_mod, Nat.cast_sub (show y ≤ x + modulus by omega),
    Nat.cast_add, ZMod.natCast_self, add_zero, sub_mul]

theorem decoded_ethlib_agreement (a b : Element)
    (ha0 : ofLE a.c0 < modulus) (ha1 : ofLE a.c1 < modulus)
    (hb0 : ofLE b.c0 < modulus) (hb1 : ofLE b.c1 < modulus) :
    decode (ethlibReference a b) =
      (decodeCoefficient (ofLE a.c0) - decodeCoefficient (ofLE b.c0),
       decodeCoefficient (ofLE a.c1) - decodeCoefficient (ofLE b.c1)) := by
  rw [ethlib_agreement a b ha0 ha1 hb0 hb1]
  exact Prod.ext (decode_sub _ _ hb0) (decode_sub _ _ hb1)

#print axioms ethlib_agreement
#print axioms decoded_ethlib_agreement

end Crypto.BlsFp2SubStandard
