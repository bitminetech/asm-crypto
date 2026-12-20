import Reference.KzgCellIndices

set_option autoImplicit false
namespace Crypto.Kzg.BatchResult

open EthLib.Cryptography.Kzg (KzgError)

def required (n : Nat) : Nat := 2097152 + 8192 * n

def errorCode : KzgError → BitVec 64
  | .invalidCommitment _ => 13
  | .invalidProof _ => 14
  | .inputLengthMismatch _ _ _ => 15
  | .cellIndexOutOfBounds _ => 16
  | .indicesNotAscending _ _ => 18
  | .notEnoughCells _ => 19
  | .tooManyCells _ => 20
  | _ => 10

variable {α : Type}

/-- An absent output leaves the caller's bytes unchanged. Defer payload checks
until the declared capacity has been compared with the required extent. -/
def run (capacity need : Nat) (f : Unit → Except KzgError α) : BitVec 64 × Option α :=
  if capacity < need then (1, none)
  else match f () with
    | .ok value => (0, some value)
    | .error e => (errorCode e, none)

theorem short {capacity need : Nat} (f : Unit → Except KzgError α)
    (h : capacity < need) : run capacity need f = (1, none) := if_pos h

theorem sufficient {capacity need : Nat} (f : Unit → Except KzgError α)
    (h : need ≤ capacity) : (run capacity need f).1 ≠ 1 := by
  rw [run, if_neg (Nat.not_lt.mpr h)]
  cases f () with
  | ok => simp
  | error e => cases e <;> simp [errorCode]

theorem success {capacity need : Nat} (f : Unit → Except KzgError α) (value : α) :
    run capacity need f = (0, some value) ↔ need ≤ capacity ∧ f () = .ok value := by
  unfold run
  split
  · rename_i h
    simp [Nat.not_le.mpr h]
  · rename_i h
    cases hf : f () <;> simp [Nat.le_of_not_lt h]

theorem no_output_on_error {capacity need : Nat} (f : Unit → Except KzgError α)
    (h : (run capacity need f).1 ≠ 0) : (run capacity need f).2 = none := by
  by_cases hs : capacity < need
  · exact congrArg Prod.snd (short f hs)
  · rw [run, if_neg hs] at h ⊢
    cases hf : f () <;> simp [hf] at h ⊢

#print axioms short
#print axioms sufficient
#print axioms success
#print axioms no_output_on_error

end Crypto.Kzg.BatchResult
