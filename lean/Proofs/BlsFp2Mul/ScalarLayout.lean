import Proofs.BlsFp2Mul.ScalarMemory

namespace Crypto.BlsFp2Mul

open Crypto.Baseline (Region)
open Crypto.Poly1305 (Word)
open Crypto.BlsFpNeg (Words)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.BlsFp2Add (Coefficients)
open Crypto.BlsFp12Conjugate (slice slice_valid slice_inside slices_disjoint)

structure Layout where
  destination : Word
  left : Word
  right : Word
  work : Word

def Layout.resolve (p : Layout) : Address → Word
  | .result off => p.destination + BitVec.ofNat 64 off
  | .inputA off => p.left + BitVec.ofNat 64 off
  | .inputB off => p.right + BitVec.ofNat 64 off
  | .scratch off => p.work + BitVec.ofNat 64 off

structure Layout.Valid (p : Layout) : Prop where
  inputA : (pairRegion p.left).Valid
  inputB : (pairRegion p.right).Valid
  output : (pairRegion p.destination).Valid
  scratch : (temporaryRegion p.work).Valid
  separateA : (temporaryRegion p.work).Disjoint (pairRegion p.left)
  separateB : (temporaryRegion p.work).Disjoint (pairRegion p.right)
  separateOut : (temporaryRegion p.work).Disjoint (pairRegion p.destination)

def slotAddress (p : Layout) (i : Fin 4) : Word := p.work + BitVec.ofNat 64 (48*i.val)

def coefficientAddress (p : Word) (i : Fin 2) : Word := p + BitVec.ofNat 64 (48*i.val)

def coeffs (m : Arm64.Memory) (base : Word) : Coefficients :=
  ⟨readWords m base, readWords m (base + 48#64)⟩

def fieldValue (m : Arm64.Memory) (p : Word) : Nat := (readWords m p).value

def currentSlots (m : Arm64.Memory) (p : Layout) : Slots :=
  ⟨fieldValue m (slotAddress p 0), fieldValue m (slotAddress p 1), fieldValue m (slotAddress p 2),
   fieldValue m (slotAddress p 3), fieldValue m p.destination⟩

theorem slot_valid {p : Layout} (valid : p.Valid) (i : Fin 4) : (fieldRegion (slotAddress p i)).Valid :=
  slice_valid (temporaryRegion p.work) (48*i.val) 48 valid.scratch
    (by change 48*i.val+48 ≤ 192; have := i.isLt; omega) (by decide)

theorem slot_inside {p : Layout} (valid : p.Valid) (i : Fin 4) (q : Word) :
    (fieldRegion (slotAddress p i)).Contains q → (temporaryRegion p.work).Contains q :=
  slice_inside (temporaryRegion p.work) (48*i.val) 48 valid.scratch
    (by change 48*i.val+48 ≤ 192; have := i.isLt; omega) (by decide) q

theorem coeff_valid (p : Word) (valid : (pairRegion p).Valid) (i : Fin 2) :
    (fieldRegion (coefficientAddress p i)).Valid :=
  slice_valid (pairRegion p) (48*i.val) 48 valid
    (by change 48*i.val+48 ≤ 96; have := i.isLt; omega) (by decide)

theorem coeff_inside (p : Word) (valid : (pairRegion p).Valid) (i : Fin 2) (q : Word) :
    (fieldRegion (coefficientAddress p i)).Contains q → (pairRegion p).Contains q :=
  slice_inside (pairRegion p) (48*i.val) 48 valid
    (by change 48*i.val+48 ≤ 96; have := i.isLt; omega) (by decide) q

theorem slots_separate {p : Layout} (valid : p.Valid) (i j : Fin 4) (distinct : i ≠ j) :
    (fieldRegion (slotAddress p i)).Disjoint (fieldRegion (slotAddress p j)) := by
  have delta : i.val ≠ j.val := fun h => distinct (Fin.ext h)
  have hi := i.isLt
  have hj := j.isLt
  by_cases before : i.val < j.val
  · exact slices_disjoint (temporaryRegion p.work) (48*i.val) 48 (48*j.val) 48 valid.scratch
      (by omega) (by change _ ≤ 192; omega) (by decide) (by decide)
  · intro q both
    exact slices_disjoint (temporaryRegion p.work) (48*j.val) 48 (48*i.val) 48 valid.scratch
      (by omega) (by change _ ≤ 192; omega) (by decide) (by decide) q both.symm

theorem scratch_vs_coefficient {p : Layout} (valid : p.Valid) (src : Word)
    (readable : (pairRegion src).Valid) (apart : (temporaryRegion p.work).Disjoint (pairRegion src))
    (slot : Fin 4) (coefficient : Fin 2) :
    (fieldRegion (slotAddress p slot)).Disjoint (fieldRegion (coefficientAddress src coefficient)) :=
  fun q both => apart q ⟨slot_inside valid slot q both.1, coeff_inside src readable coefficient q both.2⟩

theorem scratch_stored {p : Layout} (valid : p.Valid) (i : Fin 4)
    {before after : Arm64.Memory} {word : Words} (update : FieldWrite before after (slotAddress p i) word) :
    currentSlots after p = (currentSlots before p).set word.value (.scratch (48*i.val)) := by
  have value := congrArg Words.value update.result
  have keep (j : Fin 4) (other : i ≠ j) :
      fieldValue after (slotAddress p j) = fieldValue before (slotAddress p j) :=
    congrArg Words.value (update.read_other (slot_valid valid j) (slots_separate valid i j other))
  have out : fieldValue after p.destination = fieldValue before p.destination := by
    have covered := update.read_other (coeff_valid p.destination valid.output 0)
      (scratch_vs_coefficient valid _ valid.output valid.separateOut i 0)
    simpa [coefficientAddress, fieldValue] using congrArg Words.value covered
  change fieldValue after (slotAddress p i) = word.value at value
  fin_cases i
  · have a := keep 1 (by decide)
    have b := keep 2 (by decide)
    have c := keep 3 (by decide)
    have written : fieldValue after (slotAddress p 0) = word.value := value
    simp (config := {decide := true}) only [currentSlots, Slots.set, written, a, b, c, out, if_true, if_false]
  · have a := keep 0 (by decide)
    have b := keep 2 (by decide)
    have c := keep 3 (by decide)
    have written : fieldValue after (slotAddress p 1) = word.value := value
    simp (config := {decide := true}) only [currentSlots, Slots.set, written, a, b, c, out, if_true, if_false]
  · have a := keep 0 (by decide)
    have b := keep 1 (by decide)
    have c := keep 3 (by decide)
    have written : fieldValue after (slotAddress p 2) = word.value := value
    simp (config := {decide := true}) only [currentSlots, Slots.set, written, a, b, c, out, if_true, if_false]
  · have a := keep 0 (by decide)
    have b := keep 1 (by decide)
    have c := keep 2 (by decide)
    have written : fieldValue after (slotAddress p 3) = word.value := value
    simp (config := {decide := true}) only [currentSlots, Slots.set, written, a, b, c, out, if_true, if_false]

theorem inputs_kept {p : Layout} (valid : p.Valid) (i : Fin 4) {before after : Arm64.Memory} {word : Words}
    (update : FieldWrite before after (slotAddress p i) word) :
    coeffs after p.left = coeffs before p.left ∧ coeffs after p.right = coeffs before p.right := by
  have left (side : Fin 2) := update.read_other (coeff_valid _ valid.inputA side)
    (scratch_vs_coefficient valid _ valid.inputA valid.separateA i side)
  have right (side : Fin 2) := update.read_other (coeff_valid _ valid.inputB side)
    (scratch_vs_coefficient valid _ valid.inputB valid.separateB i side)
  have left0 : readWords after p.left = readWords before p.left := by simpa [coefficientAddress] using left 0
  have right0 : readWords after p.right = readWords before p.right := by simpa [coefficientAddress] using right 0
  exact ⟨congrArg₂ Coefficients.mk left0 (left 1), congrArg₂ Coefficients.mk right0 (right 1)⟩

theorem operands_match (p : Layout) (m : Arm64.Memory) (site : CallSite) :
    fieldValue m (p.resolve site.arguments.left) =
        (currentSlots m p).read (coeffs m p.left) (coeffs m p.right) site.arguments.left ∧
    fieldValue m (p.resolve site.arguments.right) =
        (currentSlots m p).read (coeffs m p.left) (coeffs m p.right) site.arguments.right := by
  cases site <;>
    simp (config := {decide := true}) [Layout.resolve, CallSite.arguments, currentSlots, Slots.read,
      coeffs, slotAddress, fieldValue]

end Crypto.BlsFp2Mul
