import Reference.BlsFpCanonical

namespace Crypto.BlsFpFromBytes

open Crypto.BlsFpNeg (FieldElement modulus)
open EthLib.Base.ByteOrder (ofBE toLE)
open EthLib.Cryptography (Montgomery)
open EthLib.Cryptography.Bls (BlsError Fp)
open EthLib.Cryptography.Montgomery (Limbs)

set_option exponentiation.threshold 1024

def inputBytes (input : FieldElement) : ByteArray := ⟨input.toArray⟩

def inputValue (input : FieldElement) : Nat :=
  ofBE (List.ofFn fun i : Fin 48 => (inputBytes input)[i.val]!)

/-- The pinned EthLib parser for all native 48-byte inputs, with a
    canonical representative in the ABI's little-endian Montgomery format. -/
def reference (input : FieldElement) : Option FieldElement :=
  (Fp.fromBytesBE (inputBytes input)).toOption.map fun a => toLE 48 (Limbs.val a.limbs)

def status (input : FieldElement) : BitVec 64 := if (reference input).isSome then 0 else 10

def radixSquared : Nat := 2 ^ 768 % modulus

theorem radixSquared_valid : radixSquared < modulus := by decide +kernel

theorem input_size (input : FieldElement) : (inputBytes input).size = 48 := input.size_toArray

theorem parsed (input : FieldElement) :
    Fp.fromBytesBE (inputBytes input) =
      if inputValue input < modulus then .ok (Fp.ofNat (inputValue input)) else .error .nonCanonicalFieldElement := by
  unfold Fp.fromBytesBE
  rw [input_size, if_neg (by decide : ¬ (48 : Nat) ≠ 48), Montgomery.ofBytesBE_eq]
  change (match (if inputValue input < modulus then some (Fp.ofNat (inputValue input)) else none) with
    | some a => Except.ok a | none => Except.error BlsError.nonCanonicalFieldElement) = _
  by_cases h : inputValue input < modulus <;> simp [h]

theorem limb_value (x : Nat) : Limbs.val (Fp.ofNat x).limbs = x * 2 ^ 384 % modulus := by
  have stored := Montgomery.Internal.limbs_cast (Fp.ofNat x)
  rw [Fp.ofNat, Montgomery.toZMod_ofNat, Montgomery.radix, ← Nat.cast_mul] at stored
  have val := congrArg ZMod.val stored
  rw [ZMod.val_cast_of_lt (Montgomery.ofNat (M := Fp.params) x).lt, ZMod.val_natCast] at val
  exact val

theorem multiply_radixSquared (x : Nat) :
    Crypto.BlsFpMul.referenceValue x radixSquared = x * 2 ^ 384 % modulus := by
  have scale : radixSquared * Crypto.BlsFpMul.radixInverse % modulus = 2 ^ 384 % modulus := by
    decide +kernel
  unfold Crypto.BlsFpMul.referenceValue
  rw [Nat.mul_assoc, Nat.mul_mod x (radixSquared * Crypto.BlsFpMul.radixInverse), scale, ← Nat.mul_mod]

theorem reference_valid (input : FieldElement) (valid : inputValue input < modulus) :
    reference input = some (toLE 48 (Crypto.BlsFpMul.referenceValue (inputValue input) radixSquared)) := by
  unfold reference
  rw [parsed, if_pos valid]
  simp only [Except.toOption, Option.map_some, limb_value, multiply_radixSquared]

theorem reference_invalid (input : FieldElement) (invalid : modulus ≤ inputValue input) :
    reference input = none := by
  simp [reference, parsed, Nat.not_lt.mpr invalid, Except.toOption]

theorem status_valid (input : FieldElement) (valid : inputValue input < modulus) : status input = 0 := by
  simp [status, reference_valid input valid]

theorem status_invalid (input : FieldElement) (invalid : modulus ≤ inputValue input) : status input = 10 := by
  simp [status, reference_invalid input invalid]

end Crypto.BlsFpFromBytes
