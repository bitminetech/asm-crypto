import Reference.BlsFp2MulFp
import Proofs.BlsFp2Mul.ScalarLayout
import Proofs.BlsFp2Mul.ARMInvocation

namespace Crypto.BlsFp2MulFp

open Crypto.Baseline (Region)
open Crypto.Poly1305 (Word)
open Crypto.BlsFpNeg (Words)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.BlsFp2Mul (FieldWrite fieldRegion pairRegion coefficientAddress coeff_valid coeff_inside
  fieldValue read_field_agree coeffs)
open Crypto.BlsFp12Conjugate (slices_disjoint)
open Crypto.BlsFpMul (referenceValue)

structure Layout where
  output : Word
  input : Word
  scalar : Word
  spill : Region

structure Layout.Valid (l : Layout) : Prop where
  output : (pairRegion l.output).Valid
  input : (pairRegion l.input).Valid
  scalar : (fieldRegion l.scalar).Valid
  outputInput : l.output = l.input ∨ (pairRegion l.output).Disjoint (pairRegion l.input)
  outputScalar : (pairRegion l.output).Disjoint (fieldRegion l.scalar)
  spillOutput : l.spill.Disjoint (pairRegion l.output)
  spillInput : l.spill.Disjoint (pairRegion l.input)
  spillScalar : l.spill.Disjoint (fieldRegion l.scalar)

structure ScalarStep (l : Layout) (i : Fin 2) (before after : Arm64.Memory) where
  backing : Arm64.Memory
  words : Words
  writes : FieldWrite backing after (coefficientAddress l.output i) words
  spill : ∀ p, ¬ l.spill.Contains p → backing.cells p = before.cells p
  value : words.value = referenceValue (fieldValue before (coefficientAddress l.input i))
    (fieldValue before l.scalar)

theorem written {l : Layout} {i : Fin 2} {m n : Arm64.Memory} (h : ScalarStep l i m n) :
    fieldValue n (coefficientAddress l.output i) =
      referenceValue (fieldValue m (coefficientAddress l.input i)) (fieldValue m l.scalar) :=
  (congrArg Words.value h.writes.result).trans h.value

theorem keeps {l : Layout} {i : Fin 2} {m n : Arm64.Memory} (h : ScalarStep l i m n)
    {a : Word} (valid : (fieldRegion a).Valid)
    (apart : (fieldRegion (coefficientAddress l.output i)).Disjoint (fieldRegion a))
    (spill : l.spill.Disjoint (fieldRegion a)) : fieldValue n a = fieldValue m a := by
  apply congrArg Words.value
  refine (h.writes.read_other valid apart).trans ?_
  apply read_field_agree _ valid
  intro p hp
  exact h.spill p (fun changed => spill p ⟨changed, hp⟩)

private theorem coefficients_apart (a : Word) (valid : (pairRegion a).Valid) :
    (fieldRegion (coefficientAddress a 0)).Disjoint (fieldRegion (coefficientAddress a 1)) :=
  slices_disjoint (pairRegion a) 0 48 48 48 valid (by decide) (by change _ ≤ 96; decide) (by decide) (by decide)

theorem keep_scalar {l : Layout} (v : l.Valid) {i : Fin 2} {m n : Arm64.Memory}
    (h : ScalarStep l i m n) : fieldValue n l.scalar = fieldValue m l.scalar :=
  keeps h v.scalar (fun p both => v.outputScalar p ⟨coeff_inside _ v.output i p both.1, both.2⟩)
    v.spillScalar

theorem keep_high_input {l : Layout} (v : l.Valid) {m n : Arm64.Memory}
    (h : ScalarStep l 0 m n) :
    fieldValue n (coefficientAddress l.input 1) = fieldValue m (coefficientAddress l.input 1) := by
  apply keeps h (coeff_valid _ v.input 1) _ (fun p both => v.spillInput p
    ⟨both.1, coeff_inside _ v.input 1 p both.2⟩)
  cases v.outputInput with
  | inl eq => rw [eq]; exact coefficients_apart _ v.input
  | inr apart =>
    exact fun p both => apart p ⟨coeff_inside _ v.output 0 p both.1, coeff_inside _ v.input 1 p both.2⟩

theorem keep_low_output {l : Layout} (v : l.Valid) {m n : Arm64.Memory}
    (h : ScalarStep l 1 m n) :
    fieldValue n (coefficientAddress l.output 0) = fieldValue m (coefficientAddress l.output 0) :=
  keeps h (coeff_valid _ v.output 0) (fun p both => coefficients_apart _ v.output p both.symm)
    (fun p both => v.spillOutput p ⟨both.1, coeff_inside _ v.output 0 p both.2⟩)

theorem stored {l : Layout} (v : l.Valid) {m n out : Arm64.Memory}
    (low : ScalarStep l 0 m n) (high : ScalarStep l 1 n out) :
    (coeffs out l.output).values = reference (coeffs m l.input).bytes (readWords m l.scalar).bytes := by
  have h0 := (keep_low_output v high).trans (written low)
  have h1 := written high
  rw [keep_high_input v low, keep_scalar v low] at h1
  have first : (coeffs out l.output).values.1 = referenceValue
      (fieldValue m (coefficientAddress l.input 0)) (fieldValue m l.scalar) := by
    change fieldValue out l.output = _
    simpa only [coefficientAddress, show BitVec.ofNat 64 (48 * (0 : Fin 2).val) = 0#64 from rfl,
      BitVec.add_zero] using h0
  have second : (coeffs out l.output).values.2 = referenceValue
      (fieldValue m (coefficientAddress l.input 1)) (fieldValue m l.scalar) := h1
  apply Prod.ext
  · unfold reference
    rw [first]
    simp only [coeffs, Crypto.BlsFp2Add.Coefficients.bytes, fieldValue, Crypto.BlsFpNeg.ofLE_words,
      coefficientAddress, show BitVec.ofNat 64 (48 * (0 : Fin 2).val) = 0#64 from rfl, BitVec.add_zero]
  · unfold reference
    rw [second]
    simp only [coeffs, Crypto.BlsFp2Add.Coefficients.bytes, fieldValue, Crypto.BlsFpNeg.ofLE_words]
    rfl

end Crypto.BlsFp2MulFp
