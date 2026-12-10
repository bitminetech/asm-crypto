import Proofs.BlsG1Add.StandardPlan
import Proofs.BlsG1Add.MemoryPlan

set_option autoImplicit false
set_option maxRecDepth 14000

namespace Crypto.BlsG1Add.Standard

open Crypto.BlsG1Add
open Crypto.Baseline (Region)

theorem output_disjoint {l : Layout} (valid : l.Valid) (out : Fin 15) (operand : Operand)
    (different : operand ≠ .temporary out) : (workSlot l out).Disjoint (operand.region l) := by
  cases operand with
  | first i =>
    intro p hit
    exact valid.inputWork false p ⟨inputSlot_inside valid false i p hit.2, workSlot_inside valid out p hit.1⟩
  | second i =>
    intro p hit
    exact valid.inputWork true p ⟨inputSlot_inside valid true i p hit.2, workSlot_inside valid out p hit.1⟩
  | temporary i =>
    have diff : out ≠ i := by
      intro eq
      apply different
      subst i
      rfl
    exact workSlots_disjoint valid out i diff

theorem stage_output_disjoint {l : Layout} (valid : l.Valid) {stage : Stage}
    (belongs : stage ∈ stages) :
    (workSlot l stage.output).Disjoint (stage.left.region l) ∧
    (workSlot l stage.output).Disjoint (stage.right.region l) := by
  have h : disjoint stage = true := List.all_eq_true.mp outputs_disjoint stage belongs
  simp only [disjoint, Bool.and_eq_true, bne_iff_ne] at h
  exact ⟨output_disjoint valid stage.output stage.left h.1,
    output_disjoint valid stage.output stage.right h.2⟩

end Crypto.BlsG1Add.Standard
