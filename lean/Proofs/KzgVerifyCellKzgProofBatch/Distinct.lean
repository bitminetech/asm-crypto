import Reference.KzgVerifyCellKzgProofBatch
import Std.Data.TreeMap.Lemmas
import Std.Data.TreeSet.Lemmas

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 2000000
namespace Crypto.Kzg.VerifyCellKzgProofBatch

open EthLib.Cryptography.Kzg (KZGCommitment)
open EthLib.Base (distinctPlaces)
open Std

local instance : TransOrd KZGCommitment where
  eq_swap {a b} := OrientedOrd.eq_swap (a := a.bytes) (b := b.bytes)
  isLE_trans {a b c} :=
    TransCmp.isLE_trans (cmp := compare) (a := a.bytes) (b := b.bytes) (c := c.bytes)

private theorem key_eq (a b : KZGCommitment) : compare a b = .eq ↔ a = b := by
  change compare a.bytes b.bytes = .eq ↔ _
  rw [LawfulEqOrd.compare_eq_iff_eq]
  cases a; cases b; simp

/-- The wrapper scans already kept commitments in order and uses the first
equal 48-byte value. A miss appends one more commitment. -/
def lookup (xs : Array KZGCommitment) (x : KZGCommitment) : Option Nat :=
  if x ∈ xs.toList then some (xs.toList.idxOf x) else none

def scanStep (acc : Array KZGCommitment × Array Nat) (x : KZGCommitment) :=
  match lookup acc.1 x with
  | some i => (acc.1, acc.2.push i)
  | none => (acc.1.push x, acc.2.push acc.1.size)

def scan (xs : List KZGCommitment) := xs.foldl scanStep (#[], #[])

private theorem lookup_append (a : Array KZGCommitment) (x y : KZGCommitment)
    (miss : lookup a x = none) :
    lookup (a.push x) y = if x = y then some a.size else lookup a y := by
  have fresh : x ∉ a.toList := by
    intro h
    simp [lookup, h] at miss
  by_cases eq : x = y
  · subst y
    simp [lookup, List.idxOf_append, fresh]
  · have ne := Ne.symm eq
    by_cases h : y ∈ a.toList <;> simp [lookup, List.idxOf_append, eq, ne, h]

abbrev Seen := TreeMap KZGCommitment Nat

private def treeStep (acc : Array KZGCommitment × Array Nat × Seen) (x : KZGCommitment) :=
  match acc.2.2.get? x with
  | some j => (acc.1, acc.2.1.push j, acc.2.2)
  | none => (acc.1.push x, acc.2.1.push acc.1.size, acc.2.2.insert x acc.1.size)

private theorem fold_agrees (xs : List KZGCommitment) (a : Array KZGCommitment)
    (places : Array Nat) (seen : Seen) (inv : ∀ x, seen.get? x = lookup a x) :
    let t := xs.foldl treeStep (a,places,seen)
    xs.foldl scanStep (a,places) = (t.1, t.2.1) := by
  induction xs generalizing a places seen with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.foldl_cons, scanStep, treeStep, inv]
    cases hit : lookup a x with
    | some j => exact ih a (places.push j) seen inv
    | none =>
      apply ih
      intro y
      change (seen.insert x a.size)[y]? = _
      simp only [TreeMap.getElem?_insert, key_eq, lookup_append a x y hit]
      exact congrArg (fun z => if x = y then some a.size else z) (inv y)

theorem scan_upstream (xs : List KZGCommitment) : scan xs = distinctPlaces xs :=
  fold_agrees xs #[] #[] ∅ (fun x => by simp [lookup])

private theorem fold_sizes (xs : List KZGCommitment) (a : Array KZGCommitment) (places : Array Nat) :
    let t := xs.foldl scanStep (a,places)
    t.1.size ≤ a.size + xs.length ∧ t.2.size = places.size + xs.length := by
  induction xs generalizing a places with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, scanStep, List.length_cons]
    cases lookup a x with
    | some j =>
      have h := ih a (places.push j)
      simp only [Array.size_push] at h
      dsimp only
      exact ⟨by omega, by omega⟩
    | none =>
      have h := ih (a.push x) (places.push a.size)
      simp only [Array.size_push] at h
      dsimp only
      exact ⟨by omega, by omega⟩

theorem distinct_sizes (xs : List KZGCommitment) :
    (distinctPlaces xs).1.size ≤ xs.length ∧ (distinctPlaces xs).2.size = xs.length := by
  rw [← scan_upstream]
  simpa [scan] using fold_sizes xs #[] #[]

private theorem fold_positions (xs : List KZGCommitment) (a : Array KZGCommitment) (places : Array Nat)
    (valid : ∀ i ∈ places, i < a.size) :
    let t := xs.foldl scanStep (a,places)
    ∀ i ∈ t.2, i < t.1.size := by
  induction xs generalizing a places with
  | nil => exact valid
  | cons x xs ih =>
    simp only [List.foldl_cons, scanStep]
    cases h : lookup a x with
    | some j =>
      apply ih a (places.push j)
      intro i hi
      rcases Array.mem_push.mp hi with old | rfl
      · exact valid i old
      · unfold lookup at h
        split at h
        · rename_i found
          have pos := List.idxOf_lt_length_iff.mpr found
          have eq := Option.some.inj h
          simpa only [eq, Array.length_toList] using pos
        · contradiction
    | none =>
      apply ih (a.push x) (places.push a.size)
      intro i hi
      rw [Array.size_push]
      rcases Array.mem_push.mp hi with old | rfl
      · exact Nat.lt_succ_of_lt (valid i old)
      · exact Nat.lt_succ_self _

theorem distinct_indices (xs : List KZGCommitment) :
    ∀ i ∈ (distinctPlaces xs).2, i < (distinctPlaces xs).1.size := by
  rw [← scan_upstream]
  exact fold_positions xs #[] #[] (by simp)

private theorem scan_nodup (xs : List KZGCommitment) (a : Array KZGCommitment)
    (is : Array Nat) (unique : a.toList.Nodup) :
    (xs.foldl scanStep (a, is)).1.toList.Nodup := by
  induction xs generalizing a is with
  | nil => exact unique
  | cons x xs ih =>
    simp only [List.foldl_cons, scanStep]
    cases h : lookup a x with
    | some j => exact ih _ _ unique
    | none =>
      have fresh : x ∉ a.toList := by
        intro hx
        simp [lookup, hx] at h
      apply ih
      rw [Array.toList_push]
      simp [List.nodup_append, unique]
      rintro y hy rfl
      exact fresh (by simpa using hy)

open EthLib.Base (firstRepeatIndex firstRepeatIndexFrom)

private theorem no_repeat (xs : List KZGCommitment) (seen : TreeSet KZGCommitment)
    (i : Nat) (unique : xs.Nodup) (fresh : ∀ x ∈ xs, x ∉ seen) :
    firstRepeatIndexFrom seen i xs = none := by
  induction xs generalizing seen i with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨new, rest⟩ := List.nodup_cons.mp unique
    rw [firstRepeatIndexFrom, if_neg (show ¬seen.contains x = true from fresh x (by simp))]
    apply ih _ _ rest
    intro y hy
    have ne : x ≠ y := by rintro rfl; exact new hy
    simp only [TreeSet.mem_insert, key_eq, ne, false_or]
    exact fresh y (List.mem_cons_of_mem _ hy)

theorem unique_retained (xs : List KZGCommitment) :
    firstRepeatIndex (distinctPlaces xs).1.toList = none := by
  rw [← scan_upstream]
  exact no_repeat _ ∅ 0 (scan_nodup xs #[] #[] (by simp)) (by simp)

#print axioms unique_retained
#print axioms distinct_indices
#print axioms scan_upstream
#print axioms distinct_sizes

end Crypto.Kzg.VerifyCellKzgProofBatch
