import Reference.BlsFp6NegStandard
import Proofs.BlsFp6Neg.Limbs

namespace Crypto.BlsFp6NegStandard

open Crypto.BlsFp6Neg
open Crypto.BlsFpNeg (modulus)
open EthLib.Base.ByteOrder (ofLE)

private theorem lift_coefficient (x : Crypto.BlsFp2Add.Coefficients) (valid : x.canonical) :
    Crypto.BlsFp2Neg.reference x.bytes = Crypto.BlsFp2NegStandard.ethlibReference x.bytes := by
  apply Crypto.BlsFp2NegStandard.reference_eq_ethlib
  · simpa only [Crypto.BlsFp2Add.Coefficients.bytes, Crypto.BlsFpNeg.ofLE_words] using valid.1
  · simpa only [Crypto.BlsFp2Add.Coefficients.bytes, Crypto.BlsFpNeg.ofLE_words] using valid.2

private theorem ethlib_components (a : Element) :
    ethlibReference a = (Crypto.BlsFp2NegStandard.ethlibReference a.c0,
      Crypto.BlsFp2NegStandard.ethlibReference a.c1, Crypto.BlsFp2NegStandard.ethlibReference a.c2) := by
  rfl

theorem reference_eq_ethlib (a : Coefficients) (canonical : a.canonical) :
    reference a.bytes = ethlibReference a.bytes := by
  rw [ethlib_components]
  change (Crypto.BlsFp2Neg.reference a.c0.bytes, Crypto.BlsFp2Neg.reference a.c1.bytes,
    Crypto.BlsFp2Neg.reference a.c2.bytes) = _
  rw [lift_coefficient _ canonical.1, lift_coefficient _ canonical.2.1, lift_coefficient _ canonical.2.2]
  rfl

theorem output_canonical {a out : Coefficients} (valid : a.canonical)
    (value : out.values = ethlibReference a.bytes) : out.canonical := by
  rw [← reference_eq_ethlib a valid] at value
  have bound (n : Nat) : (modulus - n) % modulus < modulus :=
    Nat.mod_lt _ Crypto.BlsFpNeg.modulus_positive
  change ((out.c0.c0.value, out.c0.c1.value), (out.c1.c0.value, out.c1.c1.value),
    (out.c2.c0.value, out.c2.c1.value)) =
    (((modulus - ofLE a.c0.bytes.c0) % modulus, (modulus - ofLE a.c0.bytes.c1) % modulus),
     ((modulus - ofLE a.c1.bytes.c0) % modulus, (modulus - ofLE a.c1.bytes.c1) % modulus),
     ((modulus - ofLE a.c2.bytes.c0) % modulus, (modulus - ofLE a.c2.bytes.c1) % modulus)) at value
  exact ⟨⟨lt_of_eq_of_lt (congrArg (fun p => p.1.1) value) (bound _),
      lt_of_eq_of_lt (congrArg (fun p => p.1.2) value) (bound _)⟩,
    ⟨lt_of_eq_of_lt (congrArg (fun p => p.2.1.1) value) (bound _),
      lt_of_eq_of_lt (congrArg (fun p => p.2.1.2) value) (bound _)⟩,
    ⟨lt_of_eq_of_lt (congrArg (fun p => p.2.2.1) value) (bound _),
      lt_of_eq_of_lt (congrArg (fun p => p.2.2.2) value) (bound _)⟩⟩

end Crypto.BlsFp6NegStandard
