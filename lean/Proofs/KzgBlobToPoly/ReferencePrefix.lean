import Proofs.KzgBlobToPoly.ReferenceBridge

set_option autoImplicit false

namespace Crypto.Kzg.BlobToPoly

open Crypto.Kzg.FrSub (ScalarBytes)
open Crypto.Kzg.FrInverse (encode)
open Crypto.Kzg.FrFromBytes (parse)
open EthLib.Cryptography.Bls (Fr)
open EthLib.Cryptography.Kzg (KzgError bytesToBlsField bytesToBlsFields fieldElementBytes)
open EthLib.Cryptography.Kzg.Constants (BYTES_PER_FIELD_ELEMENT)

theorem prefix_accepted (input : List ScalarBytes) (i : Nat) (inside : i < (writtenPrefix input).length) :
    ∃ raw, input[i]? = some raw ∧ parse raw = (writtenPrefix input)[i]? := by
  induction input generalizing i with
  | nil => simp [writtenPrefix] at inside
  | cons head tail ih =>
    rw [prefix_cons] at inside ⊢
    cases result : parse head with
    | some decoded =>
      simp only [result] at inside ⊢
      cases i with
      | zero => exact ⟨head, rfl, result⟩
      | succ k =>
        simp only [List.length_cons, Nat.add_lt_add_iff_right] at inside
        exact ih k inside
    | none => simp [result] at inside

theorem prefix_first_reject (input : List ScalarBytes) (rejected : (writtenPrefix input).length < input.length) :
    ∃ raw, input[(writtenPrefix input).length]? = some raw ∧ parse raw = none := by
  induction input with
  | nil => simp [writtenPrefix] at rejected
  | cons head tail ih =>
    rw [prefix_cons] at rejected ⊢
    cases result : parse head with
    | some decoded =>
      simp only [result] at rejected ⊢
      simp only [List.length_cons, Nat.add_lt_add_iff_right] at rejected
      simpa only [List.length_cons, List.getElem?_cons_succ] using ih rejected
    | none =>
      simp only [result]
      exact ⟨head, rfl, result⟩

def prefixOutcome (start : Nat) (input : List ScalarBytes) : Except KzgError (List ScalarBytes) :=
  if (writtenPrefix input).length = input.length then .ok (writtenPrefix input)
  else .error (.invalidFieldElement (some (start + (writtenPrefix input).length)))

private theorem prefix_outcome_cons (start : Nat) (head : ScalarBytes) (tail : List ScalarBytes) :
    prefixOutcome start (head :: tail) =
      match parse head with
      | none => .error (.invalidFieldElement (some start))
      | some first => (prefixOutcome (start + 1) tail).map (first :: ·) := by
  unfold prefixOutcome
  rw [prefix_cons]
  cases decoded : parse head with
  | some value =>
    simp only [decoded]
    simp only [List.length_cons, Nat.add_right_cancel_iff]
    by_cases fit : (writtenPrefix tail).length = tail.length
    · simp [fit, Except.map]
    · simp [fit, Except.map, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
  | none => simp [decoded]

private theorem list_parser (n : Nat) (input : Fin n → ScalarBytes) (start : Nat) :
    ((List.ofFn (n := n) fun i => i).mapM (fun i =>
      (((bytesToBlsField (input i)).mapError fun _ => .invalidFieldElement (some (start + i.val))).map encode))) =
      prefixOutcome start (List.ofFn input) := by
  induction n generalizing start with
  | zero => rfl
  | succ n ih =>
    rw [List.ofFn_succ, List.ofFn_succ, prefix_outcome_cons, List.mapM_cons]
    have next : (List.ofFn fun (i : Fin n) => i.succ).mapM (fun i =>
        (((bytesToBlsField (input i)).mapError fun _ => .invalidFieldElement (some (start + i.val))).map encode)) =
        prefixOutcome (start + 1) (List.ofFn fun i => input i.succ) := by
      have mapped : (List.ofFn fun (i : Fin n) => i.succ) =
          (List.ofFn fun (i : Fin n) => i).map Fin.succ :=
        (List.map_ofFn (f := fun (i : Fin n) => i) (g := Fin.succ)).symm
      rw [mapped, List.mapM_map]
      simpa only [Function.comp_apply, Fin.val_succ, Nat.add_assoc, Nat.add_comm 1] using
        ih (fun i => input i.succ) (start + 1)
    rw [next, ← field_parser]
    cases bytesToBlsField (input 0) <;> rfl

private theorem list_encoded {α : Type} (f : α → Except KzgError Fr) (xs : List α) :
    (xs.mapM f).map (List.map encode) = xs.mapM (fun x => (f x).map encode) := by
  induction xs with
  | nil => rfl
  | cons head tail ih =>
    rw [List.mapM_cons, List.mapM_cons, ← ih]
    cases f head <;> cases tail.mapM f <;> rfl

private theorem encoded_array {α : Type} (f : α → Except KzgError Fr) (xs : Array α) :
    (xs.mapM f).map (·.map encode) =
    (xs.toList.mapM (fun item => (f item).map encode)).map List.toArray := by
  rw [Array.mapM_eq_mapM_toList, ← list_encoded]
  cases xs.toList.mapM f with
  | error => rfl
  | ok xs =>
    change Except.ok (xs.toArray.map encode) = Except.ok ((xs.map encode).toArray)
    simp

theorem reference_outcome {count : Nat} (input : Vector UInt8 (count * BYTES_PER_FIELD_ELEMENT)) :
    reference input = (prefixOutcome 0 (List.ofFn fun i => fieldElementBytes input i)).map List.toArray := by
  unfold reference bytesToBlsFields
  rw [encoded_array, Array.finRange, Array.toList_ofFn]
  congr 1
  simpa only [Nat.zero_add] using list_parser count (fieldElementBytes input) 0

/-- The pinned parser determines both the complete result and the first bad index.
The accepted prefix is stored as canonical Montgomery words. -/
structure PinnedResult {n : Nat}
    (input : Vector UInt8 (n * BYTES_PER_FIELD_ELEMENT)) (word : Nat → Nat) : Prop where
  outcome : reference input =
    (prefixOutcome 0 (List.ofFn fun i => fieldElementBytes input i)).map List.toArray
  montgomery : let fields := List.ofFn fun i => fieldElementBytes input i
    ∀ i < (writtenPrefix fields).length, ∃ raw field,
      fields[i]? = some raw ∧ bytesToBlsField raw = .ok field ∧
      word i = Crypto.Kzg.FrInverse.encodeValue field ∧ word i < Crypto.Kzg.FrSub.modulus ∧
      Crypto.Kzg.FrInverse.decodeValue (word i) = field

theorem pinned_result {n : Nat}
    (input : Vector UInt8 (n * BYTES_PER_FIELD_ELEMENT)) (word : Nat → Nat)
    (fits : ∀ i, word i < 2 ^ 256)
    (written : let fields := List.ofFn fun i => fieldElementBytes input i
      ∀ i < (writtenPrefix fields).length,
        some (EthLib.Base.ByteOrder.toLE 32 (word i)) = (writtenPrefix fields)[i]?) :
    PinnedResult input word := by
  refine ⟨reference_outcome input, ?_⟩
  intro fields i inside
  obtain ⟨raw, atInput, parsed⟩ := prefix_accepted fields i inside
  have verified := (field_parser raw).trans (parsed.trans (written i inside).symm)
  cases decoded : bytesToBlsField raw with
  | error err => simp [decoded, Except.map, Except.toOption] at verified
  | ok field =>
    simp only [decoded, Except.map, Except.toOption, Option.some.injEq] at verified
    exact ⟨raw, field, atInput, decoded, montgomery_word _ _ (fits i) verified.symm⟩

end Crypto.Kzg.BlobToPoly
