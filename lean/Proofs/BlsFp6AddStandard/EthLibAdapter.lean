import Reference.BlsFp6AddStandard
import Proofs.BlsFp2AddStandard.EthLibAdapter
import Proofs.BlsFp6Add.Limbs

set_option maxHeartbeats 1500000

namespace Crypto.BlsFp6AddStandard

open Crypto.BlsFp6Add (Coefficients)
open Crypto.BlsFpNeg (modulus)
open EthLib.Base.ByteOrder (ofLE)

private theorem coefficient_agreement (a b : Crypto.BlsFp2Add.Coefficients)
    (ha : a.canonical) (hb : b.canonical) :
    Crypto.BlsFp2AddStandard.ethlibReference a.bytes b.bytes =
      Crypto.BlsFp2Add.reference a.bytes b.bytes := by
  apply Crypto.BlsFp2AddStandard.ethlib_agreement
  · simpa only [Crypto.BlsFp2Add.Coefficients.bytes, Crypto.BlsFpNeg.ofLE_words] using ha.1
  · simpa only [Crypto.BlsFp2Add.Coefficients.bytes, Crypto.BlsFpNeg.ofLE_words] using ha.2
  · simpa only [Crypto.BlsFp2Add.Coefficients.bytes, Crypto.BlsFpNeg.ofLE_words] using hb.1
  · simpa only [Crypto.BlsFp2Add.Coefficients.bytes, Crypto.BlsFpNeg.ofLE_words] using hb.2

theorem ethlib_agreement (a b : Coefficients) (ha : a.canonical) (hb : b.canonical) :
    ethlibReference a.bytes b.bytes = Crypto.BlsFp6Add.reference a.bytes b.bytes :=
  Prod.ext (coefficient_agreement _ _ ha.1 hb.1)
    (Prod.ext (coefficient_agreement _ _ ha.2.1 hb.2.1)
      (coefficient_agreement _ _ ha.2.2 hb.2.2))

def decode (v : Crypto.BlsFp6Add.Value) :
    (ZMod modulus × ZMod modulus) × (ZMod modulus × ZMod modulus) × (ZMod modulus × ZMod modulus) :=
  (Crypto.BlsFp2AddStandard.decode v.1, Crypto.BlsFp2AddStandard.decode v.2.1,
    Crypto.BlsFp2AddStandard.decode v.2.2)

def decoded (v : Coefficients) :=
  decode (v.c0.values, v.c1.values, v.c2.values)

private theorem decode_add (x y : Nat) :
    Crypto.BlsFp2AddStandard.decodeCoefficient ((x + y) % modulus) =
      Crypto.BlsFp2AddStandard.decodeCoefficient x + Crypto.BlsFp2AddStandard.decodeCoefficient y := by
  simp only [Crypto.BlsFp2AddStandard.decodeCoefficient, ZMod.natCast_mod, Nat.cast_add, add_mul]

theorem decoded_ethlib_agreement (a b : Coefficients) (ha : a.canonical) (hb : b.canonical) :
    decode (ethlibReference a.bytes b.bytes) =
      ((decoded a).1 + (decoded b).1, (decoded a).2.1 + (decoded b).2.1,
        (decoded a).2.2 + (decoded b).2.2) := by
  rw [ethlib_agreement a b ha hb]
  simp only [decode, decoded, Crypto.BlsFp6Add.reference, Crypto.BlsFp6Add.Coefficients.bytes,
    Crypto.BlsFp2AddStandard.decode, Crypto.BlsFp2Add.reference, Crypto.BlsFpAdd.reference, Crypto.BlsFp2Add.Coefficients.bytes,
    Crypto.BlsFp2Add.Coefficients.values, Crypto.BlsFpNeg.ofLE_words]
  exact Prod.ext (Prod.ext (decode_add _ _) (decode_add _ _))
    (Prod.ext (Prod.ext (decode_add _ _) (decode_add _ _)) (Prod.ext (decode_add _ _) (decode_add _ _)))

theorem output_canonical {a b out : Coefficients} (ha : a.canonical) (hb : b.canonical)
    (value : out.values = ethlibReference a.bytes b.bytes) : out.canonical := by
  rw [ethlib_agreement _ _ ha hb] at value
  have bound (n : Nat) : n % modulus < modulus :=
    Nat.mod_lt _ Crypto.BlsFpNeg.modulus_positive
  simp only [Crypto.BlsFp6Add.Coefficients.canonical, Crypto.BlsFp2Add.Coefficients.canonical]
  exact ⟨⟨lt_of_eq_of_lt (congrArg (fun p => p.1.1) value) (bound _),
      lt_of_eq_of_lt (congrArg (fun p => p.1.2) value) (bound _)⟩,
    ⟨lt_of_eq_of_lt (congrArg (fun p => p.2.1.1) value) (bound _),
      lt_of_eq_of_lt (congrArg (fun p => p.2.1.2) value) (bound _)⟩,
    ⟨lt_of_eq_of_lt (congrArg (fun p => p.2.2.1) value) (bound _),
      lt_of_eq_of_lt (congrArg (fun p => p.2.2.2) value) (bound _)⟩⟩

#print axioms ethlib_agreement
#print axioms decoded_ethlib_agreement
#print axioms output_canonical

end Crypto.BlsFp6AddStandard
