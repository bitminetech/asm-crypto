import Proofs.BlsFp2SquareStandard.Storage

namespace Crypto.BlsFp2SquareStandard

open Crypto.BlsFp2Mul (fieldValue coefficientAddress fieldRegion)
open Crypto.BlsFpNeg (modulus)

def Ready (site : Site) (layout : Layout) (mem : Arm64.Memory) : Prop :=
  fieldValue mem (layout.resolve site.arguments.left) < modulus ∧
    fieldValue mem (layout.resolve site.arguments.right) < modulus

theorem initial_ready (l : Layout) (m : Arm64.Memory)
    (bounds : (Crypto.BlsFp2Mul.coeffs m l.input).canonical) :
    Ready .sum l m := by
  refine ⟨?_, bounds.2⟩
  change fieldValue m (l.input + 0#64) < modulus
  rw [BitVec.add_zero]
  exact bounds.1

theorem difference_ready {l : Layout} (valid : l.Valid) {m n : Arm64.Memory}
    (start : Ready .sum l m) (sum : ScalarStep .sum l m n) : Ready .difference l n := by
  change fieldValue n (coefficientAddress l.input 0) < modulus ∧
    fieldValue n (coefficientAddress l.input 1) < modulus
  rw [read_inputs valid ⟨by decide, by decide⟩ sum 0, read_inputs valid ⟨by decide, by decide⟩ sum 1]
  exact start

theorem cross_ready {l : Layout} (valid : l.Valid) {m n : Arm64.Memory}
    (before : Ready .difference l m) (step : ScalarStep .difference l m n) : Ready .cross l n := by
  change fieldValue n (coefficientAddress l.input 0) < modulus ∧ fieldValue n (coefficientAddress l.input 1) < modulus
  rw [read_inputs valid ⟨by decide, by decide⟩ step 0, read_inputs valid ⟨by decide, by decide⟩ step 1]
  exact before

set_option maxRecDepth 16000 in
set_option maxHeartbeats 1500000 in
theorem real_ready {l : Layout} (v : l.Valid) {m m₁ m₂ m₃ : Arm64.Memory}
    (sum : ScalarStep .sum l m m₁) (difference : ScalarStep .difference l m₁ m₂)
    (cross : ScalarStep .cross l m₂ m₃) : Ready .real l m₃ := by
  change fieldValue m₃ (scratchAddress l 0) < modulus ∧ fieldValue m₃ (scratchAddress l 1) < modulus
  refine ⟨?_, ?_⟩
  · rw [keeps_scratch v cross 0 (Crypto.BlsFp2Mul.slots_separate v.asMul 2 0 (by decide)),
      keeps_scratch v difference 0 (Crypto.BlsFp2Mul.slots_separate v.asMul 1 0 (by decide))]
    have stored := written (l := l) (s := .sum) sum
    change fieldValue m₁ (scratchAddress l 0) = Crypto.BlsFp2Mul.add _ _ at stored
    rw [stored]
    exact Crypto.BlsFp2Mul.add_bound _ _
  · rw [keeps_scratch v cross 1 (Crypto.BlsFp2Mul.slots_separate v.asMul 2 1 (by decide))]
    have stored := written (l := l) (s := .difference) difference
    change fieldValue m₂ (scratchAddress l 1) = Crypto.BlsFp2Mul.subtract _ _ at stored
    rw [stored]
    exact Crypto.BlsFp2Mul.subtract_bound _ _

set_option maxRecDepth 16000 in
set_option maxHeartbeats 1500000 in
theorem imaginary_ready {l : Layout} (v : l.Valid) {m₂ m₃ m₄ : Arm64.Memory}
    (cross : ScalarStep .cross l m₂ m₃) (real : ScalarStep .real l m₃ m₄) :
    Ready .imaginary l m₄ := by
  have apart : (fieldRegion (coefficientAddress l.output 0)).Disjoint (fieldRegion (scratchAddress l 2)) :=
    fun p h => Crypto.BlsFp2Mul.scratch_vs_coefficient v.asMul l.output v.output v.outputApart 2 0 p h.symm
  have h : fieldValue m₄ (scratchAddress l 2) < modulus := by
    rw [keeps_scratch v real 2 apart]
    have stored := written (l := l) (s := .cross) cross
    change fieldValue m₃ (scratchAddress l 2) = Crypto.BlsFpMul.referenceValue _ _ at stored
    rw [stored]
    exact Crypto.BlsFp2Mul.multiply_bound _ _
  exact ⟨h, h⟩

end Crypto.BlsFp2SquareStandard
