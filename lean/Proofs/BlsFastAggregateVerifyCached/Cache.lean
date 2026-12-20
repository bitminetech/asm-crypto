import Reference.BlsFastAggregateVerifyCached
import Proofs.BlsKeyCacheFill.Agreement

set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 3000000

namespace Crypto.BlsFastAggregateVerifyCached

open Crypto.BlsKeyCacheFill (Entry fill checked fill_valid fill_checked)
open EthLib.Cryptography.Bls (G1)
variable {keys : KeyTable} {old : Cache} {count i j : Nat} {indices : List Nat}

def ValidCache (count : Nat) (old : Cache) := ∀ i, i < count → (old i).Valid

def Warm (keys : KeyTable) (indices : List Nat) (count : Nat) (old : Cache) :=
  ∀ i ∈ indices, i < count → (old i).hit (keys i)

theorem updated_same (keys : KeyTable) (old : Cache) (i : Nat) :
    updated keys old i i = fill (keys i) (old i) := if_pos rfl

theorem updated_other (neq : j ≠ i) :
    updated keys old i j = old j := if_neg neq

theorem updated_hit (hit : (old i).hit (keys i)) : updated keys old i = old := by
  funext j
  by_cases eq : j = i
  · subst j
    rw [updated_same,fill,if_pos hit]
  · exact updated_other eq

theorem updated_valid (h : ValidCache count old) (keys : KeyTable) (i : Nat) :
    ValidCache count (updated keys old i) := by
  intro j hj
  by_cases eq : j = i
  · subst j
    rw [updated_same]
    exact fill_valid _ (h i hj)
  · rw [updated_other eq]
    exact h j hj

theorem visit_valid (h : ValidCache count old) (keys : KeyTable) (indices : List Nat) :
    ValidCache count (visit keys count indices old) := by
  induction indices generalizing old with
  | nil => exact h
  | cons i tail ih =>
    rw [visit]
    split
    · cases G1.keyValidatePoint (keys i) with
      | error => exact updated_valid h _ _
      | ok => exact ih (updated_valid h _ _)
    · exact h

theorem Warm.unchanged (h : Warm keys indices count old) : visit keys count indices old = old := by
  induction indices with
  | nil => rfl
  | cons i tail ih =>
    rw [visit]
    split
    · rename_i bound
      have hit := updated_hit (h i List.mem_cons_self bound)
      have rest := ih (fun j hj => h j (List.mem_cons_of_mem _ hj))
      cases G1.keyValidatePoint (keys i) <;> simp only [hit,rest]
    · rfl

theorem visit_outside (h : j ∉ indices ∨ count ≤ j) :
    visit keys count indices old j = old j := by
  induction indices generalizing old with
  | nil => rfl
  | cons i tail ih =>
    rw [visit]
    split
    · rename_i bound
      have neq : j ≠ i := by
        rintro rfl
        exact h.elim (fun no => no List.mem_cons_self) (Nat.not_le.mpr bound)
      have rest := ih (old := updated keys old i)
        (h.imp_left fun no hit => no (List.mem_cons_of_mem _ hit))
      cases G1.keyValidatePoint (keys i) <;> simp only [rest,updated_other neq]
    · rfl

theorem selected (h : ValidCache count old) (bound : i < count) (keys : KeyTable) :
    updated keys old i i = checked (keys i) (old i) :=
  (updated_same keys old i).trans (fill_checked (h i bound))

#print axioms updated_same
#print axioms updated_other
#print axioms updated_hit
#print axioms updated_valid
#print axioms visit_valid
#print axioms Warm.unchanged
#print axioms visit_outside
#print axioms selected

end Crypto.BlsFastAggregateVerifyCached
