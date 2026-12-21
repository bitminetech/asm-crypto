import Reference.KzgRecoverCellsAndKzgProofs

set_option autoImplicit false
namespace Crypto.Kzg.RecoverCellsAndKzgProofs

inductive Route where
  | mismatch | few | many | proceed
  deriving DecidableEq

def route (v : Input) : Route :=
  if v.cells.size = v.indices.length then
    if v.indices.length < 64 then .few else if 128 < v.indices.length then .many else .proceed
  else .mismatch

theorem decision (v : Input) (space : BatchResult.required 0 ≤ v.capacity) :
    match route v with
    | .mismatch => reference v = (15,none)
    | .few => reference v = (19,none)
    | .many => reference v = (20,none)
    | .proceed => v.cells.size = v.indices.length ∧ 64 ≤ v.indices.length ∧ v.indices.length ≤ 128 := by
  unfold route
  by_cases same : v.cells.size = v.indices.length
  · rw [if_pos same]
    by_cases few : v.indices.length < 64
    · rw [if_pos few]
      simpa only [if_pos few] using count_error v space same (.inl few)
    rw [if_neg few]
    by_cases many : 128 < v.indices.length
    · rw [if_pos many]
      simpa only [if_neg few] using count_error v space same (.inr many)
    rw [if_neg many]
    exact ⟨same,Nat.le_of_not_lt few,Nat.le_of_not_lt many⟩
  · rw [if_neg same]
    exact mismatch v space same

def Route.code : Route → BitVec 64
  | .mismatch => 15
  | .few => 19
  | .many => 20
  | .proceed => 0

theorem rejection {v : Input} (space : BatchResult.required 0 ≤ v.capacity)
    (bad : route v ≠ .proceed) : reference v = ((route v).code,none) := by
  have h := decision v space
  cases eq : route v <;> rw [eq] at h
  case proceed => exact (bad eq).elim
  all_goals exact h

#print axioms rejection
#print axioms decision
end Crypto.Kzg.RecoverCellsAndKzgProofs
