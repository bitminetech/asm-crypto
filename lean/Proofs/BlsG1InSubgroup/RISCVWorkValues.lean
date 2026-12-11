import Proofs.BlsG1InSubgroup.RISCVFieldContext

namespace Crypto.BlsG1InSubgroup.RISCV64

open Crypto.RISCV64 (Addr CPU MemorySchedule)
open Crypto.RISCV64.SailPort (Machine)
open Crypto.BlsG1InSubgroup.Image (riscvBetaDelta)
open Crypto.Baseline (Region)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.BlsFp12Conjugate (slice slice_inside slice_valid slices_disjoint)
open Crypto.Kzg.FrMul.RISCV64 (stackRegion)
open EthLib.Cryptography.Bls (Fp)

set_option maxRecDepth 16000

def workAddr (s : CPU) (slot : Fin 7) : Addr := s.reg 2#5 + BitVec.ofNat 64 (48 * slot.val)

def fieldOutputSlot (i : Fin 10) : Fin 7 := [3,4,5,6,5,5,3,4,5,3][i.val]!

theorem field_output_slot (s : CPU) (i : Fin 10) :
    (fieldSite i).output s = workAddr s (fieldOutputSlot i) := by
  fin_cases i <;> rfl

theorem work_slot_extent {s original : CPU} (slot : Fin 7)
    (position : s.reg 2#5 = original.reg 2#5 - 448#64) :
    fieldRegion (workAddr s slot) = slice (fullStack original) (2048 + 48 * slot.val) 48 :=
  work_field_slice position _

theorem FieldStep.keep_work {base : Addr} {i : Fin 10} {original s t : CPU}
    {answer old : Fp} {slot : Fin 7}
    (step : FieldStep base i original s t answer)
    (memory : FieldCallerMemory base original s)
    (separate : slot ≠ fieldOutputSlot i) (value : FieldValue s (workAddr s slot) old) :
    FieldValue t (workAddr t slot) old := by
  have stackSame := step.returnState.retained 2#5 (by decide)
  have address : workAddr t slot = workAddr s slot := by simp only [workAddr,stackSame]
  rw [address]
  apply value.preserved
  intro j hj
  have valid := memory.stackValid
  have extent := work_slot_extent slot memory.stackPosition
  have bounded (k : Fin 7) : 2048 + 48 * k.val + 48 ≤ (fullStack original).bytes := by
    change 2048 + 48 * k.val + 48 ≤ 2496
    have := k.isLt
    omega
  have inside : (fieldRegion (workAddr s slot)).Contains (workAddr s slot + BitVec.ofNat 64 j) := by
    apply caller_region_contains_offset
    · rw [extent]
      exact slice_valid _ _ _ valid (bounded slot) (by decide)
    · exact hj
  have kept : (fullStack original).Contains (workAddr s slot + BitVec.ofNat 64 j) := by
    rw [extent] at inside
    exact slice_inside _ _ _ valid (bounded slot) (by decide) _ inside
  apply step.localMemory _ (.inr (.inl kept))
  · intro scratch
    rw [product_stack_slice memory.stackPosition] at scratch
    rw [extent] at inside
    exact slices_disjoint _ 1968 80 _ 48 valid (by omega) (bounded slot) (by decide) (by decide) _
      ⟨scratch,inside⟩
  · intro output
    rw [field_output_slot, work_slot_extent _ memory.stackPosition] at output
    rw [extent] at inside
    have different : slot.val ≠ (fieldOutputSlot i).val := fun same => separate (Fin.ext same)
    rcases lt_or_gt_of_ne different with before | after
    · exact slices_disjoint _ _ 48 _ 48 valid (by omega) (bounded (fieldOutputSlot i)) (by decide) (by decide) _
        ⟨inside,output⟩
    · exact slices_disjoint _ _ 48 _ 48 valid (by omega) (bounded slot) (by decide) (by decide) _
        ⟨output,inside⟩

theorem FieldStep.work_output {base : Addr} {i : Fin 10} {original s t : CPU}
    {answer : Fp} (step : FieldStep base i original s t answer) :
    FieldValue t (workAddr t (fieldOutputSlot i)) answer := by
  have same := step.returnState.retained 2#5 (by decide)
  have address : workAddr t (fieldOutputSlot i) = workAddr s (fieldOutputSlot i) := by
    simp only [workAddr,same]
  rw [address,← field_output_slot]
  exact step.output

def inputAddr (s : CPU) (slot : Fin 3) : Addr := s.reg 9#5 + BitVec.ofNat 64 (48 * slot.val)

def betaAddr (base : Addr) : Addr := base + BitVec.ofInt 64 riscvBetaDelta

theorem FieldStep.keep_input {base : Addr} {i : Fin 10} {original s t : CPU}
    {answer old : Fp} {slot : Fin 3}
    (step : FieldStep base i original s t answer)
    (memory : FieldCallerMemory base original s) (value : FieldValue s (inputAddr s slot) old) :
    FieldValue t (inputAddr t slot) old := by
  have same := step.returnState.retained 9#5 (by decide)
  have address : inputAddr t slot = inputAddr s slot := by simp only [inputAddr,same]
  rw [address]
  apply value.preserved
  intro j hj
  have extent : fieldRegion (inputAddr s slot) = slice (originalPoint original) (48 * slot.val) 48 :=
    point_field_slice memory.originalPointPointer _
  have bounded : 48 * slot.val + 48 ≤ (originalPoint original).bytes := by
    change 48 * slot.val + 48 ≤ 144
    have := slot.isLt
    omega
  have inside : (fieldRegion (inputAddr s slot)).Contains (inputAddr s slot + BitVec.ofNat 64 j) := by
    apply caller_region_contains_offset
    · rw [extent]
      exact slice_valid _ _ _ memory.pointValid bounded (by decide)
    · exact hj
  rw [extent] at inside
  have held := slice_inside _ _ _ memory.pointValid bounded (by decide) _ inside
  exact step.memory _ (.inl (.inr (.inr (.inr (.inl held))))) (fun scratch => memory.pointApart _ ⟨scratch,held⟩)

theorem FieldStep.keep_beta {base : Addr} {i : Fin 10} {original s t : CPU}
    {answer old : Fp} (step : FieldStep base i original s t answer)
    (memory : FieldCallerMemory base original s) (value : FieldValue s (betaAddr base) old) :
    FieldValue t (betaAddr base) old := by
  apply value.preserved
  intro j hj
  have held := caller_region_contains_offset (betaLiteral base) memory.betaValid j hj
  exact step.memory _ (.inl (.inr (.inr (.inl held)))) (fun scratch => memory.betaApart _ ⟨scratch,held⟩)

def WorkValues (s : CPU) (values : Fin 7 → Option Fp) : Prop :=
  ∀ j v, values j = some v → FieldValue s (workAddr s j) v

theorem FieldStep.update {base : Addr} {i : Fin 10} {original s t : CPU}
    {answer : Fp} {values : Fin 7 → Option Fp}
    (step : FieldStep base i original s t answer)
    (memory : FieldCallerMemory base original s) (before : WorkValues s values) :
    WorkValues t (Function.update values (fieldOutputSlot i) (some answer)) := by
  intro j v read
  by_cases eq : j = fieldOutputSlot i
  · subst j
    simp only [Function.update_self,Option.some.injEq] at read
    rw [← read]
    exact step.work_output
  · rw [Function.update_of_ne eq] at read
    exact step.keep_work memory eq (before j v read)

#print axioms FieldStep.keep_input
#print axioms FieldStep.keep_beta
#print axioms FieldStep.update
#print axioms FieldStep.keep_work
#print axioms FieldStep.work_output

end Crypto.BlsG1InSubgroup.RISCV64
