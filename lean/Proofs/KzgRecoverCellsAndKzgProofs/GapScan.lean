import Proofs.KzgRecoverCellsAndKzgProofs.Prefixes

set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace Crypto.Kzg.RecoverCellsAndKzgProofs.Gap
open Crypto.Reference.KzgCellIndices (indexValue)
open Pipeline (gaps)

def present (v : Input) (i j : Nat) :=
  ((v.indices.drop j).map indexValue).contains i

variable {v : Input} {i j : Nat}

theorem first (v : Input) (i : Nat) :
    present v i 0 = (v.indices.map indexValue).toArray.contains i := by
  simp [present]

theorem last (le : v.indices.length ≤ j) : present v i j = false := by
  simp [present,List.drop_eq_nil_of_le le]

theorem test (lt : j < v.indices.length) :
    present v i j = (decide (indexValue v.indices[j] = i) || present v i (j+1)) := by
  unfold present
  rw [List.drop_eq_getElem_cons lt,List.map_cons,List.contains_cons]
  by_cases eq : i = indexValue v.indices[j]
  · rw [eq,beq_self_eq_true,decide_eq_true rfl]
  · rw [beq_eq_false_iff_ne.mpr eq,decide_eq_false (Ne.symm eq)]

theorem found (lt : j < v.indices.length) (eq : indexValue v.indices[j] = i) :
    present v i j = true := by rw [test lt,decide_eq_true eq,Bool.true_or]

theorem skip (lt : j < v.indices.length) (ne : indexValue v.indices[j] ≠ i) :
    present v i j = present v i (j+1) := by rw [test lt,decide_eq_false ne,Bool.false_or]

theorem unchanged (hit : present v i 0 = true) : gaps v (i+1) = gaps v i := by
  rw [first] at hit
  rw [Pipeline.gapsStep,if_pos hit]

theorem append (miss : present v i 0 = false) : gaps v (i+1) = (gaps v i).push i := by
  rw [first] at miss
  rw [Pipeline.gapsStep,miss,if_neg (by decide)]

theorem room (r : Ready v) (lt : i < 128) (miss : present v i 0 = false) :
    (gaps v i).size < 64 := by
  have hi := Pipeline.gapsSize r (i := i+1) lt
  rw [append miss,Array.size_push] at hi
  exact hi

#print axioms first
#print axioms last
#print axioms test
#print axioms found
#print axioms skip
#print axioms unchanged
#print axioms append
#print axioms room
end Crypto.Kzg.RecoverCellsAndKzgProofs.Gap
