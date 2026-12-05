import EthLib.Cryptography.Bls.Fp
import EthLib.Cryptography.Proofs.Montgomery
import Reference.BlsFpMul

namespace Crypto.BlsFpCanonical

set_option exponentiation.threshold 512

open Crypto.BlsFpNeg (FieldElement modulus)
open Crypto.BlsFpMul (radixInverse)
open EthLib.Base.ByteOrder (ofLE toLE)
open EthLib.Cryptography (Montgomery)
open EthLib.Cryptography.Bls (Fp)
open EthLib.Cryptography.Montgomery (Limbs)

theorem modulus_agrees : Fp.modulus = modulus := rfl

private theorem input_fits (input : FieldElement) (valid : ofLE input < modulus) :
    ofLE input < 2 ^ (32 * 12) := Nat.lt_trans valid (by decide +kernel : modulus < _)

/-- Interpret the canonical little-endian storage as an EthLib Montgomery residue. -/
def decode (input : FieldElement) (valid : ofLE input < modulus) : Fp :=
  ⟨Limbs.ofNat (ofLE input), by
    rw [Limbs.val_ofNat, Nat.mod_eq_of_lt (input_fits input valid)]
    exact valid⟩

/-- Keep EthLib's field value and return it in the library's six little-endian limbs. -/
def referenceBytes (input : FieldElement) : FieldElement :=
  if valid : ofLE input < modulus then toLE 48 (Fp.val (decode input valid)) else toLE 48 0

private theorem radix_inverse : (Montgomery.radix Fp.params)⁻¹ = (radixInverse : ZMod Fp.params.p) := by
  apply Montgomery.Internal.radix_cancel
  rw [Montgomery.Internal.radix_inv_mul, Montgomery.radix, ← Nat.cast_mul]
  change ((1 : Nat) : ZMod Fp.params.p) = ((radixInverse * 2 ^ (32 * 12) : Nat) : ZMod Fp.params.p)
  exact (ZMod.natCast_eq_natCast_iff _ _ _).2 (by decide +kernel)

theorem reference_eq (input : FieldElement) (valid : ofLE input < modulus) :
    referenceBytes input = toLE 48 (ofLE input * radixInverse % modulus) := by
  unfold referenceBytes
  rw [dif_pos valid, Fp.val, Montgomery.toNat_eq, Montgomery.toZMod, radix_inverse]
  change toLE 48 (((Limbs.val (Limbs.ofNat (n := 12) (ofLE input)) : ZMod Fp.params.p) *
      (radixInverse : ZMod Fp.params.p)).val) = _
  rw [Limbs.val_ofNat, Nat.mod_eq_of_lt (input_fits input valid), ← Nat.cast_mul, ZMod.val_natCast]
  rfl

theorem multiply_one (input : FieldElement) (valid : ofLE input < modulus) :
    Crypto.BlsFpMul.referenceBytes input (toLE 48 1) = referenceBytes input := by
  rw [reference_eq input valid]
  simp [Crypto.BlsFpMul.referenceBytes, Crypto.BlsFpMul.referenceValue, EthLib.Base.ByteOrder.ofLE_toLE]

end Crypto.BlsFpCanonical
