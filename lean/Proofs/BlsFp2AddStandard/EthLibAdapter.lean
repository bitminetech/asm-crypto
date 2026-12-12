import Reference.BlsFp2AddStandard
import Proofs.BlsFpAdd.EthLibAdapter

namespace Crypto.BlsFp2AddStandard

open Crypto.BlsFp2Add (Element)
open Crypto.BlsFpNeg (modulus)
open EthLib.Base.ByteOrder (ofLE)

theorem ethlib_agreement (a b : Element)
    (ha0 : ofLE a.c0 < modulus) (ha1 : ofLE a.c1 < modulus)
    (hb0 : ofLE b.c0 < modulus) (hb1 : ofLE b.c1 < modulus) :
    ethlibReference a b = Crypto.BlsFp2Add.reference a b := by
  exact Prod.ext
    (Crypto.BlsFpAdd.ethlib_agreement a.c0 b.c0 ha0 hb0)
    (Crypto.BlsFpAdd.ethlib_agreement a.c1 b.c1 ha1 hb1)

end Crypto.BlsFp2AddStandard

namespace Crypto.BlsFp2AddStandard

open Crypto.BlsFp2Add (Element)
open Crypto.BlsFpNeg (modulus)
open Crypto.BlsFpMul (radixInverse)
open EthLib.Base.ByteOrder (ofLE)

def decodeCoefficient (n : Nat) : ZMod modulus := (n : ZMod modulus) * radixInverse

def decode (a : Nat × Nat) : ZMod modulus × ZMod modulus :=
  (decodeCoefficient a.1, decodeCoefficient a.2)

private theorem decode_add (x y : Nat) :
    decodeCoefficient ((x + y) % modulus) = decodeCoefficient x + decodeCoefficient y := by
  simp only [decodeCoefficient, ZMod.natCast_mod, Nat.cast_add, add_mul]

theorem decoded_ethlib_agreement (a b : Element)
    (ha0 : ofLE a.c0 < modulus) (ha1 : ofLE a.c1 < modulus)
    (hb0 : ofLE b.c0 < modulus) (hb1 : ofLE b.c1 < modulus) :
    decode (ethlibReference a b) =
      (decodeCoefficient (ofLE a.c0) + decodeCoefficient (ofLE b.c0),
       decodeCoefficient (ofLE a.c1) + decodeCoefficient (ofLE b.c1)) := by
  rw [ethlib_agreement a b ha0 ha1 hb0 hb1]
  exact Prod.ext (decode_add _ _) (decode_add _ _)

#print axioms ethlib_agreement
#print axioms decoded_ethlib_agreement

end Crypto.BlsFp2AddStandard
