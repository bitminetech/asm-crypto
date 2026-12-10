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


open Crypto.BlsFpNeg (Words)
open Crypto.BlsFpNeg.ARM64 (writeWords)
open Crypto.BlsFp2Mul (FieldWrite fieldValue)

theorem effect_from_write {l : Layout} {stage : Stage} {before after backing : Arm64.Memory}
    {answer : Words} (valid : l.Valid)
    (memory : after = writeWords backing (workSlot l stage.output).base answer)
    (frame : ∀ p, ¬l.spill.Contains p → backing.cells p = before.cells p)
    (value : answer.value = stage.operation.residue (operandValue l before stage.left)
      (operandValue l before stage.right)) : StageEffect l stage before after := by
  have stores : FieldWrite backing after (workSlot l stage.output).base answer := by
    rw [memory]
    exact FieldWrite.of_store _ _ _ (workSlot_valid valid _)
  refine ⟨?_, fun p noSpill noResult => (stores.outside p noResult).trans (frame p noSpill)⟩
  unfold temporaryValue fieldValue
  rw [stores.result]
  exact value


/-- The double is written into workspace slots 6–8 before selection. -/
def doubleRegion (l : Layout) : Region := BlsFp12Conjugate.slice (workRegion l) 288 144

theorem double_input_disjoint {l : Layout} (valid : l.Valid) (second : Bool) :
    (doubleRegion l).Disjoint (BlsG1Double.pointRegion (source l second)) := by
  intro p hit
  have workspace : (workRegion l).Contains p :=
    BlsFp12Conjugate.slice_inside _ 288 144 valid.work (by change 432 ≤ 720; decide) (by decide) p hit.1
  exact valid.inputWork second p ⟨hit.2, workspace⟩

theorem selector_input_disjoint {l : Layout} (valid : l.Valid) (second : Bool) :
    (workRegion l).Disjoint (BlsG1Double.pointRegion (source l second)) := by
  intro p hit
  exact valid.inputWork second p ⟨hit.2, hit.1⟩

end Crypto.BlsG1Add.Standard
