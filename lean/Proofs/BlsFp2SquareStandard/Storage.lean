import Proofs.BlsFp2Square.Arithmetic
import Proofs.BlsFp2SquareStandard.CallSites
import Proofs.BlsFp2Mul.ScalarLayout

namespace Crypto.BlsFp2SquareStandard

open Crypto.BlsFp2Mul (FieldWrite fieldRegion pairRegion temporaryRegion coefficientAddress coeff_valid coeff_inside
  fieldValue read_field_agree)
open Crypto.BlsFp2Square (reference coefficients)
open Crypto.BlsFpNeg (Words)
open Crypto.BlsFp2Square (reference coefficients)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.Baseline (Region)
open Crypto.Poly1305 (Word)

structure Layout where
  output : Word
  input : Word
  scratch : Word
  leafSpill : Region

def Layout.resolve (layout : Layout) : Slot → Word
  | .input n => layout.input + BitVec.ofNat 64 n
  | .result n => layout.output + BitVec.ofNat 64 n
  | .temporary n => layout.scratch + BitVec.ofNat 64 n

structure Layout.Valid (layout : Layout) : Prop where
  input : (pairRegion layout.input).Valid
  output : (pairRegion layout.output).Valid
  scratch : (temporaryRegion layout.scratch).Valid
  inputApart : (temporaryRegion layout.scratch).Disjoint (pairRegion layout.input)
  outputApart : (temporaryRegion layout.scratch).Disjoint (pairRegion layout.output)
  spillInput : layout.leafSpill.Disjoint (pairRegion layout.input)
  spillOutput : layout.leafSpill.Disjoint (pairRegion layout.output)
  spillScratch : layout.leafSpill.Disjoint (temporaryRegion layout.scratch)

def Layout.asMul (l : Layout) : Crypto.BlsFp2Mul.Layout := ⟨l.output, l.input, l.input, l.scratch⟩

theorem Layout.Valid.asMul {l : Layout} (v : l.Valid) : l.asMul.Valid :=
  ⟨v.input, v.input, v.output, v.scratch, v.inputApart, v.inputApart, v.outputApart⟩

def Operation.compute : Operation → Nat → Nat → Nat
  | .add => Crypto.BlsFp2Mul.add
  | .subtract => Crypto.BlsFp2Mul.subtract
  | .multiply => Crypto.BlsFpMul.referenceValue

/-- A scalar call may spill only inside the nested ABI frame. Its result write
    covers one complete coefficient, and the arithmetic reads the pre-call words. -/
structure ScalarStep (site : Site) (l : Layout) (before after : Arm64.Memory) where
  backing : Arm64.Memory
  word : Words
  writes : FieldWrite backing after (l.resolve site.arguments.result) word
  spill : ∀ p, ¬ l.leafSpill.Contains p → backing.cells p = before.cells p
  value : word.value = site.op.compute
    (fieldValue before (l.resolve site.arguments.left))
    (fieldValue before (l.resolve site.arguments.right))

def scratchAddress (l : Layout) (i : Fin 4) := Crypto.BlsFp2Mul.slotAddress l.asMul i

theorem keep_other {l : Layout} {s : Site} {m n : Arm64.Memory} (run : ScalarStep s l m n)
    {p : Word} (valid : (fieldRegion p).Valid)
    (apart : (fieldRegion (l.resolve s.arguments.result)).Disjoint (fieldRegion p))
    (saved : l.leafSpill.Disjoint (fieldRegion p)) : fieldValue n p = fieldValue m p := by
  apply congrArg Words.value
  refine (run.writes.read_other valid apart).trans ?_
  apply read_field_agree _ valid
  intro addr held
  exact run.spill addr (fun changed => saved addr ⟨changed, held⟩)

theorem read_inputs {l : Layout} (v : l.Valid) {m n : Arm64.Memory} {s : Site}
    (early : s ≠ .real ∧ s ≠ .imaginary) (run : ScalarStep s l m n) (i : Fin 2) :
    fieldValue n (coefficientAddress l.input i) = fieldValue m (coefficientAddress l.input i) := by
  have away : l.leafSpill.Disjoint (fieldRegion (coefficientAddress l.input i)) :=
    fun p h => v.spillInput p ⟨h.1, coeff_inside _ v.input i p h.2⟩
  have apart (j : Fin 4) := Crypto.BlsFp2Mul.scratch_vs_coefficient v.asMul l.input v.input v.inputApart j i
  cases s
  · exact keep_other run (coeff_valid _ v.input i) (apart 0) away
  · exact keep_other run (coeff_valid _ v.input i) (apart 1) away
  · exact keep_other run (coeff_valid _ v.input i) (apart 2) away
  · exact False.elim (early.1 rfl)
  · exact False.elim (early.2 rfl)

theorem input_operand0 (l : Layout) : l.resolve (.input 0) = coefficientAddress l.input 0 := rfl
theorem input_operand1 (l : Layout) : l.resolve (.input 48) = coefficientAddress l.input 1 := rfl
theorem output_operand0 (l : Layout) : l.resolve (.result 0) = coefficientAddress l.output 0 := rfl
theorem output_operand1 (l : Layout) : l.resolve (.result 48) = coefficientAddress l.output 1 := rfl

theorem keeps_scratch {l : Layout} (v : l.Valid) {m n : Arm64.Memory} {s : Site} (run : ScalarStep s l m n)
    (i : Fin 4) (apart : (fieldRegion (l.resolve s.arguments.result)).Disjoint (fieldRegion (scratchAddress l i))) :
    fieldValue n (scratchAddress l i) = fieldValue m (scratchAddress l i) :=
  keep_other run (Crypto.BlsFp2Mul.slot_valid v.asMul i) apart
    (fun p h => v.spillScratch p ⟨h.1, Crypto.BlsFp2Mul.slot_inside v.asMul i p h.2⟩)

theorem written {l : Layout} {s : Site} {before after : Arm64.Memory} (run : ScalarStep s l before after) :
    fieldValue after (l.resolve s.arguments.result) =
      s.op.compute (fieldValue before (l.resolve s.arguments.left)) (fieldValue before (l.resolve s.arguments.right)) :=
  (congrArg Words.value run.writes.result).trans run.value

set_option maxRecDepth 16000 in
set_option maxHeartbeats 1700000 in
theorem square_stored {l : Layout} (v : l.Valid) {m m₁ m₂ m₃ m₄ out : Arm64.Memory}
    (sum : ScalarStep .sum l m m₁) (difference : ScalarStep .difference l m₁ m₂)
    (cross : ScalarStep .cross l m₂ m₃) (real : ScalarStep .real l m₃ m₄)
    (imaginary : ScalarStep .imaginary l m₄ out)
    (canonical : fieldValue m (coefficientAddress l.input 1) < BlsFpNeg.modulus) :
    (Crypto.BlsFp2Mul.coeffs out l.output).values = reference (Crypto.BlsFp2Mul.coeffs m l.input).bytes := by
  let x := fieldValue m (coefficientAddress l.input 0)
  let y := fieldValue m (coefficientAddress l.input 1)
  have mulInputs : (fieldValue m₂ (coefficientAddress l.input 0) = x) ∧
      (fieldValue m₂ (coefficientAddress l.input 1) = y) :=
    ⟨(read_inputs v ⟨by decide, by decide⟩ difference 0).trans (read_inputs v ⟨by decide, by decide⟩ sum 0),
      (read_inputs v ⟨by decide, by decide⟩ difference 1).trans (read_inputs v ⟨by decide, by decide⟩ sum 1)⟩
  have sumVal : fieldValue m₃ (scratchAddress l 0) = Crypto.BlsFp2Mul.add x y := by
    rw [keeps_scratch v cross 0 (Crypto.BlsFp2Mul.slots_separate v.asMul 2 0 (by decide)),
      keeps_scratch v difference 0 (Crypto.BlsFp2Mul.slots_separate v.asMul 1 0 (by decide))]
    have facts := written (l := l) (s := .sum) sum
    change fieldValue m₁ (scratchAddress l 0) = Crypto.BlsFp2Mul.add x y at facts
    exact facts
  have diffVal : fieldValue m₃ (scratchAddress l 1) = Crypto.BlsFp2Mul.subtract x y := by
    rw [keeps_scratch v cross 1 (Crypto.BlsFp2Mul.slots_separate v.asMul 2 1 (by decide))]
    have facts := written (l := l) (s := .difference) difference
    change fieldValue m₂ (scratchAddress l 1) =
      Crypto.BlsFp2Mul.subtract (fieldValue m₁ (coefficientAddress l.input 0))
        (fieldValue m₁ (coefficientAddress l.input 1)) at facts
    rw [facts, read_inputs v ⟨by decide, by decide⟩ sum 0, read_inputs v ⟨by decide, by decide⟩ sum 1]
  have pairVal : fieldValue m₄ (scratchAddress l 2) = Crypto.BlsFpMul.referenceValue x y := by
    have apart : (fieldRegion (coefficientAddress l.output 0)).Disjoint (fieldRegion (scratchAddress l 2)) :=
      fun q h => Crypto.BlsFp2Mul.scratch_vs_coefficient v.asMul l.output v.output v.outputApart 2 0 q h.symm
    rw [keeps_scratch v real 2 apart]
    have facts := written (l := l) (s := .cross) cross
    change fieldValue m₃ (scratchAddress l 2) =
      Crypto.BlsFpMul.referenceValue (fieldValue m₂ (coefficientAddress l.input 0))
        (fieldValue m₂ (coefficientAddress l.input 1)) at facts
    rw [facts, mulInputs.1, mulInputs.2]
  have realVal : fieldValue out (coefficientAddress l.output 0) =
      Crypto.BlsFpMul.referenceValue (Crypto.BlsFp2Mul.add x y) (Crypto.BlsFp2Mul.subtract x y) := by
    have apart : (fieldRegion (coefficientAddress l.output 1)).Disjoint (fieldRegion (coefficientAddress l.output 0)) := by
      intro p both
      have known := Crypto.BlsFp12Conjugate.slices_disjoint (pairRegion l.output) 0 48 48 48 v.output
        (by decide) (by change _ ≤ 96; decide) (by decide) (by decide) p
      exact known both.symm
    have keep : fieldValue out (coefficientAddress l.output 0) = fieldValue m₄ (coefficientAddress l.output 0) :=
      keep_other imaginary (coeff_valid _ v.output 0) apart
        (fun p h => v.spillOutput p ⟨h.1, coeff_inside _ v.output 0 p h.2⟩)
    rw [keep]
    have facts := written (l := l) (s := .real) real
    change fieldValue m₄ (coefficientAddress l.output 0) =
      Crypto.BlsFpMul.referenceValue (fieldValue m₃ (scratchAddress l 0))
        (fieldValue m₃ (scratchAddress l 1)) at facts
    rw [facts, sumVal, diffVal]
  have imaginaryVal : fieldValue out (coefficientAddress l.output 1) =
      Crypto.BlsFp2Mul.add (Crypto.BlsFpMul.referenceValue x y) (Crypto.BlsFpMul.referenceValue x y) := by
    have facts := written (l := l) (s := .imaginary) imaginary
    change fieldValue out (coefficientAddress l.output 1) =
      Crypto.BlsFp2Mul.add (fieldValue m₄ (scratchAddress l 2)) (fieldValue m₄ (scratchAddress l 2)) at facts
    rw [facts, pairVal]
  have referenceBytes := coefficients (Crypto.BlsFp2Mul.coeffs m l.input).bytes
  have inputs : EthLib.Base.ByteOrder.ofLE (Crypto.BlsFp2Mul.coeffs m l.input).bytes.c0 = x ∧
      EthLib.Base.ByteOrder.ofLE (Crypto.BlsFp2Mul.coeffs m l.input).bytes.c1 = y := by
    constructor
    · have eq := Crypto.BlsFpNeg.ofLE_words (readWords m l.input)
      change EthLib.Base.ByteOrder.ofLE (readWords m l.input).bytes = x
      simpa only [x, fieldValue, coefficientAddress, show BitVec.ofNat 64 (48 * (0 : Fin 2).val) = 0#64 from rfl,
        BitVec.add_zero] using eq
    · exact Crypto.BlsFpNeg.ofLE_words (readWords m (l.input + 48#64))
  specialize referenceBytes (by rw [inputs.2]; exact canonical)
  rw [inputs.1, inputs.2] at referenceBytes
  have finalReal : (Crypto.BlsFp2Mul.coeffs out l.output).values.1 =
      Crypto.BlsFpMul.referenceValue (Crypto.BlsFp2Mul.add x y) (Crypto.BlsFp2Mul.subtract x y) := by
    change fieldValue out l.output = _
    simpa only [coefficientAddress, show BitVec.ofNat 64 (48 * (0 : Fin 2).val) = 0#64 from rfl,
      BitVec.add_zero] using realVal
  exact (Prod.ext finalReal imaginaryVal).trans referenceBytes

end Crypto.BlsFp2SquareStandard
