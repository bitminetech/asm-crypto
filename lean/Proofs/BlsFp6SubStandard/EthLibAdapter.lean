import Reference.BlsFp6SubStandard
import Proofs.BlsFp2SubStandard.EthLibAdapter
import Proofs.BlsFp6Sub.Limbs

set_option maxHeartbeats 1500000

namespace Crypto.BlsFp6SubStandard

open Crypto.BlsFp6Sub (Coefficients)
open Crypto.BlsFpNeg (modulus)
open EthLib.Base.ByteOrder (ofLE)

private theorem coefficient_agreement (a b : Crypto.BlsFp2Add.Coefficients)
    (ha : a.canonical) (hb : b.canonical) :
    Crypto.BlsFp2SubStandard.ethlibReference a.bytes b.bytes =
      Crypto.BlsFp2Sub.reference a.bytes b.bytes := by
  change _ = Crypto.BlsFp2SubStandard.reference a.bytes b.bytes
  apply Crypto.BlsFp2SubStandard.ethlib_agreement
  · simpa only [Crypto.BlsFp2Add.Coefficients.bytes, Crypto.BlsFpNeg.ofLE_words] using ha.1
  · simpa only [Crypto.BlsFp2Add.Coefficients.bytes, Crypto.BlsFpNeg.ofLE_words] using ha.2
  · simpa only [Crypto.BlsFp2Add.Coefficients.bytes, Crypto.BlsFpNeg.ofLE_words] using hb.1
  · simpa only [Crypto.BlsFp2Add.Coefficients.bytes, Crypto.BlsFpNeg.ofLE_words] using hb.2

theorem ethlib_agreement (a b : Coefficients) (ha : a.canonical) (hb : b.canonical) :
    ethlibReference a.bytes b.bytes = Crypto.BlsFp6Sub.reference a.bytes b.bytes :=
  Prod.ext (coefficient_agreement _ _ ha.1 hb.1)
    (Prod.ext (coefficient_agreement _ _ ha.2.1 hb.2.1)
      (coefficient_agreement _ _ ha.2.2 hb.2.2))

def decode (v : Crypto.BlsFp6Sub.Value) :
    (ZMod modulus × ZMod modulus) × (ZMod modulus × ZMod modulus) × (ZMod modulus × ZMod modulus) :=
  (Crypto.BlsFp2SubStandard.decode v.1, Crypto.BlsFp2SubStandard.decode v.2.1,
    Crypto.BlsFp2SubStandard.decode v.2.2)

def decoded (v : Coefficients) :=
  decode (v.c0.values, v.c1.values, v.c2.values)

private theorem decoded_coefficient (a b : Crypto.BlsFp2Add.Coefficients)
    (ha : a.canonical) (hb : b.canonical) :
    Crypto.BlsFp2SubStandard.decode (Crypto.BlsFp2SubStandard.ethlibReference a.bytes b.bytes) =
      Crypto.BlsFp2SubStandard.decode a.values - Crypto.BlsFp2SubStandard.decode b.values := by
  have agree := Crypto.BlsFp2SubStandard.decoded_ethlib_agreement a.bytes b.bytes
    (by simpa only [Crypto.BlsFp2Add.Coefficients.bytes, Crypto.BlsFpNeg.ofLE_words] using ha.1)
    (by simpa only [Crypto.BlsFp2Add.Coefficients.bytes, Crypto.BlsFpNeg.ofLE_words] using ha.2)
    (by simpa only [Crypto.BlsFp2Add.Coefficients.bytes, Crypto.BlsFpNeg.ofLE_words] using hb.1)
    (by simpa only [Crypto.BlsFp2Add.Coefficients.bytes, Crypto.BlsFpNeg.ofLE_words] using hb.2)
  simpa only [Crypto.BlsFp2Add.Coefficients.bytes, Crypto.BlsFp2Add.Coefficients.values,
    Crypto.BlsFpNeg.ofLE_words] using agree

theorem decoded_ethlib_agreement (a b : Coefficients) (ha : a.canonical) (hb : b.canonical) :
    decode (ethlibReference a.bytes b.bytes) =
      ((decoded a).1 - (decoded b).1, (decoded a).2.1 - (decoded b).2.1,
        (decoded a).2.2 - (decoded b).2.2) :=
  Prod.ext (decoded_coefficient _ _ ha.1 hb.1)
    (Prod.ext (decoded_coefficient _ _ ha.2.1 hb.2.1)
      (decoded_coefficient _ _ ha.2.2 hb.2.2))

theorem output_canonical {a b out : Coefficients} (ha : a.canonical) (hb : b.canonical)
    (value : out.values = ethlibReference a.bytes b.bytes) : out.canonical := by
  rw [ethlib_agreement _ _ ha hb] at value
  have bound (n : Nat) : n % modulus < modulus :=
    Nat.mod_lt _ Crypto.BlsFpNeg.modulus_positive
  simp only [Crypto.BlsFp6Sub.Coefficients.canonical, Crypto.BlsFp2Add.Coefficients.canonical]
  exact ⟨⟨lt_of_eq_of_lt (congrArg (fun p => p.1.1) value) (bound _),
      lt_of_eq_of_lt (congrArg (fun p => p.1.2) value) (bound _)⟩,
    ⟨lt_of_eq_of_lt (congrArg (fun p => p.2.1.1) value) (bound _),
      lt_of_eq_of_lt (congrArg (fun p => p.2.1.2) value) (bound _)⟩,
    ⟨lt_of_eq_of_lt (congrArg (fun p => p.2.2.1) value) (bound _),
      lt_of_eq_of_lt (congrArg (fun p => p.2.2.2) value) (bound _)⟩⟩

#print axioms ethlib_agreement
#print axioms decoded_ethlib_agreement
#print axioms output_canonical

end Crypto.BlsFp6SubStandard
