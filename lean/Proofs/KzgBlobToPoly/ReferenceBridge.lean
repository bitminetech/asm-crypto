import Reference.KzgBlobToPoly
import EthLib.Cryptography.Proofs.Bls.Fr
import Proofs.KzgFrInverse.Scalar

set_option autoImplicit false

namespace Crypto.Kzg.BlobToPoly

open Crypto.Kzg.FrSub (ScalarBytes modulus)
open Crypto.Kzg.FrInverse (encode encodeValue)
open Crypto.Kzg.FrFromDigest (digestValue referenceBytes)
open Crypto.Kzg.FrFromBytes (parse)
open EthLib.Cryptography.Kzg (KzgError bytesToBlsField)
open EthLib.Cryptography.Bls (Fr)
open EthLib.Base.ByteOrder (ofBE)

theorem decode_field (b : ScalarBytes) :
    bytesToBlsField b =
      if digestValue b < modulus then .ok (Fr.ofNat (digestValue b)) else .error (.invalidFieldElement none) := by
  unfold bytesToBlsField Fr.fromBytesBE
  simp only [EthLib.Base.size_packBytes, ne_eq, not_true_eq_false, ↓reduceIte]
  have bytes : (List.ofFn (n := 32) fun k => (EthLib.Base.packBytes b)[0 + k.val]!) = b.toList := by
    apply List.ext_getElem (by simp)
    intro i left right
    simp only [List.getElem_ofFn, Nat.zero_add]
    rw [getElem!_pos (EthLib.Base.packBytes b) i (by rw [EthLib.Base.size_packBytes]; simpa using left)]
    rfl
  rw [EthLib.Cryptography.Montgomery.ofBytesBE_eq]
  rw [bytes, show Fr.params.p = modulus from rfl]
  by_cases fit : digestValue b < modulus
  · have bounded : ofBE b.toList < modulus := fit
    simp only [if_pos bounded, if_pos fit]
    rfl
  · have unbounded : ¬ofBE b.toList < modulus := fit
    simp only [if_neg unbounded, if_neg fit]

theorem field_parser (b : ScalarBytes) : ((bytesToBlsField b).map encode).toOption = parse b := by
  rw [decode_field]
  by_cases fit : digestValue b < modulus
  · rw [if_pos fit, Crypto.Kzg.FrFromBytes.parse_valid b fit]
    have val := Fr.val_ofNat_of_lt (show digestValue b < Fr.modulus from fit)
    simp only [Except.map, Except.toOption, encode, encodeValue, val]
    rfl
  · rw [if_neg fit, Crypto.Kzg.FrFromBytes.parse_invalid b (Nat.le_of_not_gt fit)]
    rfl

theorem montgomery_word (value : Nat) (field : Fr)
    (fits : value < 2 ^ 256) (bytes : EthLib.Base.ByteOrder.toLE 32 value = encode field) :
    value = encodeValue field ∧ value < modulus ∧ Crypto.Kzg.FrInverse.decodeValue value = field := by
  have encoded := Crypto.Kzg.FrInverse.encoded_canonical field
  have fitField : encodeValue field < 2 ^ 256 := encoded.trans (by decide +kernel)
  have same := congrArg EthLib.Base.ByteOrder.ofLE bytes
  unfold encode at same
  rw [EthLib.Base.ByteOrder.ofLE_toLE, EthLib.Base.ByteOrder.ofLE_toLE] at same
  change value % 256 ^ 32 = encodeValue field % 256 ^ 32 at same
  have size : 256 ^ 32 = 2 ^ 256 := by decide +kernel
  rw [size] at same
  rw [
    Nat.mod_eq_of_lt fits, Nat.mod_eq_of_lt fitField] at same
  exact ⟨same, same.symm ▸ encoded, same.symm ▸ Crypto.Kzg.FrInverse.decode_encodeValue field⟩

theorem prefix_cons (head : ScalarBytes) (tail : List ScalarBytes) :
    writtenPrefix (head :: tail) =
      match parse head with
      | some value => value :: writtenPrefix tail
      | none => [] := by
  rw [← field_parser]
  change (match bytesToBlsField head with
    | .ok value => encode value :: writtenPrefix tail
    | .error _ => []) = _
  cases bytesToBlsField head <;> rfl

theorem prefix_bounded (input : List ScalarBytes) : (writtenPrefix input).length ≤ input.length := by
  induction input with
  | nil => rfl
  | cons head tail ih =>
    rw [prefix_cons]
    split <;> simp [ih]

end Crypto.Kzg.BlobToPoly
