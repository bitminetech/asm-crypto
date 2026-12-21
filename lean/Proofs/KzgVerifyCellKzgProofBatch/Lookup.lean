import Proofs.KzgVerifyCellKzgProofBatch.Distinct

set_option autoImplicit false
namespace Crypto.Kzg.VerifyCellKzgProofBatch
open EthLib.Cryptography.Kzg (KZGCommitment)

namespace Lookup

def position (keys : Array KZGCommitment) (key : KZGCommitment) :=
  keys.toList.idxOf key

variable {keys : Array KZGCommitment} {key : KZGCommitment} {j : Nat}

theorem bound (keys : Array KZGCommitment) (key : KZGCommitment) :
    position keys key ≤ keys.size := by
  simpa only [position,Array.length_toList] using
    (List.idxOf_le_length (l := keys.toList) (a := key))

private theorem first (xs : List KZGCommitment) (key : KZGCommitment)
    (i : Nat) (lt : i < xs.length) (le : i ≤ xs.idxOf key) :
    xs[i] = key ↔ i = xs.idxOf key := by
  induction xs generalizing i with
  | nil => contradiction
  | cons x xs ih =>
    by_cases eq : x = key
    · subst x
      rw [List.idxOf_cons_self] at le
      have : i = 0 := Nat.eq_zero_of_le_zero le
      subst i
      simp
    have pos : (x :: xs).idxOf key = xs.idxOf key + 1 := by
      have miss : (x == key) = false := Bool.eq_false_iff.mpr (fun hit => eq (eq_of_beq hit))
      simp [List.idxOf_cons,miss]
    rw [pos] at le ⊢
    cases i with
    | zero => simp [eq]
    | succ i =>
      simp only [List.length_cons,Nat.succ_lt_succ_iff] at lt
      simpa only [List.getElem_cons_succ,Nat.succ.injEq] using
        ih i lt (Nat.le_of_succ_le_succ le)

theorem inspect (lt : j < keys.size) (le : j ≤ position keys key) :
    keys[j].bytes = key.bytes ↔ j = position keys key := by
  have step := first keys.toList key j (by simpa using lt) le
  rw [Array.getElem_toList] at step
  refine Iff.trans ?_ step
  generalize keys[j] = x
  cases x
  cases key
  simp

theorem step (keys : Array KZGCommitment) (indices : Array Nat) (key : KZGCommitment) :
    scanStep (keys,indices) key =
      (if position keys key = keys.size then keys.push key else keys,
       indices.push (position keys key)) := by
  by_cases mem : key ∈ keys.toList
  · have lt : position keys key < keys.size := by
      simpa only [position,Array.length_toList] using List.idxOf_lt_length_iff.mpr mem
    rw [if_neg (Nat.ne_of_lt lt)]
    simp [scanStep,lookup,mem,position]
  · have eq : position keys key = keys.size :=
      (List.idxOf_eq_length mem).trans Array.length_toList
    simp [scanStep,lookup,mem,eq]

#print axioms bound
#print axioms inspect
#print axioms step
end Lookup
end Crypto.Kzg.VerifyCellKzgProofBatch
