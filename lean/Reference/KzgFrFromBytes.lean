import Reference.KzgFrFromDigest
import Reference.KzgFrInverse

namespace Crypto.Kzg.FrFromBytes

open Crypto.Kzg.FrSub (ScalarBytes modulus)
open Crypto.Kzg.FrFromDigest (digestValue)

/-- Parse a canonical big-endian KZG scalar and return its Montgomery representation. -/
def parse (input : ScalarBytes) : Option ScalarBytes :=
  if digestValue input < modulus then some (Crypto.Kzg.FrFromDigest.referenceBytes input) else none

def status (input : ScalarBytes) : BitVec 64 := if (parse input).isSome then 0 else 10

theorem parse_valid (input : ScalarBytes) (valid : digestValue input < modulus) :
    parse input = some (Crypto.Kzg.FrFromDigest.referenceBytes input) := by simp [parse, valid]

theorem parse_invalid (input : ScalarBytes) (invalid : modulus ≤ digestValue input) :
    parse input = none := by simp [parse, Nat.not_lt.mpr invalid]

theorem status_valid (input : ScalarBytes) (valid : digestValue input < modulus) : status input = 0 := by
  simp [status, parse_valid input valid]

theorem status_invalid (input : ScalarBytes) (invalid : modulus ≤ digestValue input) : status input = 10 := by
  simp [status, parse_invalid input invalid]

open EthLib.Cryptography.Bls (Fr BlsError)
open EthLib.Cryptography (Montgomery)
open EthLib.Base (packBytes)
open EthLib.Base.ByteOrder (ofLE ofLE_toLE)
open Crypto.Kzg.FrInverse (decode decodeValue radix_inverse)

/-- The pinned parser succeeds precisely for integers below the scalar modulus. -/
theorem pinned_parse (input : ScalarBytes) :
    Fr.fromBytesBE input = if digestValue input < modulus then .ok (Fr.ofNat (digestValue input))
      else .error .nonCanonicalFieldElement := by
  unfold Fr.fromBytesBE
  simp only [EthLib.Base.size_packBytes, ne_eq, not_true_eq_false, ↓reduceIte]
  have bytes : (List.ofFn (n := 32) fun k => (packBytes input)[0 + k.val]!) = input.toList := by
    apply List.ext_getElem (by simp)
    intro i hi _
    simp only [List.getElem_ofFn, Nat.zero_add]
    rw [getElem!_pos (packBytes input) i (by rw [EthLib.Base.size_packBytes]; simpa using hi)]
    rfl
  rw [Montgomery.ofBytesBE_eq, bytes]
  change (match (if digestValue input < modulus then some (Fr.ofNat (digestValue input)) else none) with
      | some a => Except.ok a
      | none => Except.error BlsError.nonCanonicalFieldElement) = _
  by_cases valid : digestValue input < modulus <;> simp [valid]

theorem decode_reference (input : ScalarBytes) (valid : digestValue input < modulus) :
    decode (Crypto.Kzg.FrFromDigest.referenceBytes input) = Fr.ofNat (digestValue input) := by
  have range : Crypto.Kzg.FrFromDigest.referenceValue input < modulus := Nat.mod_lt _ (by decide)
  have fits : Crypto.Kzg.FrFromDigest.referenceValue input < 2 ^ 256 :=
    range.trans (by decide)
  have value : ofLE (Crypto.Kzg.FrFromDigest.referenceBytes input) =
      Crypto.Kzg.FrFromDigest.referenceValue input := by
    unfold Crypto.Kzg.FrFromDigest.referenceBytes
    rw [ofLE_toLE, Nat.mod_eq_of_lt]
    exact fits
  unfold decode decodeValue
  rw [value, Crypto.Kzg.FrFromDigest.referenceValue, Nat.mod_mul_mod, Nat.mul_assoc,
    Nat.mul_mod (digestValue input), show 2 ^ 256 * Crypto.Kzg.FrMul.radixInverse % modulus = 1 from radix_inverse,
    Nat.mul_one, Nat.mod_eq_of_lt (Nat.mod_lt _ (by decide)), Nat.mod_eq_of_lt valid]

theorem status_pinned (input : ScalarBytes) :
    status input = match Fr.fromBytesBE input with
      | .ok _ => 0
      | .error _ => 10 := by
  rw [pinned_parse]
  by_cases valid : digestValue input < modulus
  · simp [valid, status_valid _ valid]
  · simp [valid, status_invalid _ (Nat.not_lt.mp valid)]

theorem native_pinned (input : ScalarBytes) :
    (parse input).map decode = (Fr.fromBytesBE input).toOption := by
  rw [pinned_parse]
  by_cases valid : digestValue input < modulus
  · simp [valid, parse_valid _ valid, decode_reference _ valid, Except.toOption]
  · simp [valid, parse_invalid _ (Nat.not_lt.mp valid), Except.toOption]

/-- The value and status obligation against EthLib, with physical output rollback on failure. -/
def PinnedResult (input : ScalarBytes) (returned : BitVec 64) (bytes : ScalarBytes)
    (rollback : Prop) : Prop :=
  match Fr.fromBytesBE input with
  | .ok value => returned = 0 ∧ ofLE bytes < modulus ∧ decode bytes = value
  | .error _ => returned = 10 ∧ rollback

theorem pinned_result (input : ScalarBytes) (returned : BitVec 64) (bytes : ScalarBytes)
    (rollback : Prop) (statusEq : returned = status input)
    (output : match parse input with
      | some expected => bytes = expected
      | none => rollback) :
    PinnedResult input returned bytes rollback := by
  unfold PinnedResult
  rw [pinned_parse, statusEq]
  by_cases valid : digestValue input < modulus
  · rw [if_pos valid, status_valid _ valid]
    rw [parse_valid _ valid] at output
    refine ⟨rfl, ?_, by rw [output]; exact decode_reference _ valid⟩
    rw [output, Crypto.Kzg.FrFromDigest.referenceBytes, ofLE_toLE]
    have range : Crypto.Kzg.FrFromDigest.referenceValue input < modulus := Nat.mod_lt _ (by decide)
    rw [Nat.mod_eq_of_lt (range.trans (by decide : modulus < 256 ^ 32))]
    exact range
  · rw [if_neg valid, status_invalid _ (Nat.not_lt.mp valid)]
    rw [parse_invalid _ (Nat.not_lt.mp valid)] at output
    exact ⟨rfl, output⟩

end Crypto.Kzg.FrFromBytes
