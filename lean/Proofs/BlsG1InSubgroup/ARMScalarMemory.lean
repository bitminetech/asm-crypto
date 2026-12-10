import Proofs.BlsG1InSubgroup.ARMWrapperRegions

set_option maxRecDepth 12000

namespace Crypto.BlsG1InSubgroup.ARM64

open Arm64 (State)
open Crypto.Baseline
open Crypto.BlsFp12Conjugate (slice slice_inside slice_valid)
open Crypto.BlsG1Mul.ARM64.Standard (EntryMemory entryPoint entryScalar entryOutput outerStack addBase)

structure ScalarMemory (base : Word) (initial current : State) : Prop where
  stackValid : (fullStack initial).Valid
  stackRead : ∀ a, (fullStack initial).Contains a → current.mem.canRead a 1 = true
  stackWrite : ∀ a, (fullStack initial).Contains a → current.mem.canWrite a 1 = true
  inputValid : (originalPoint initial).Valid
  inputAway : (fullStack initial).Disjoint (originalPoint initial)
  inputRead : ∀ a, (originalPoint initial).Contains a → current.mem.canRead a 1 = true
  constantValid : (scalarLiteral base).Valid
  constantAway : (fullStack initial).Disjoint (scalarLiteral base)
  constantRead : ∀ a, (scalarLiteral base).Contains a → current.mem.canRead a 1 = true
  poolAway : ∀ op, (fullStack initial).Disjoint (BlsG1Add.Standard.ARM64.constantPool (addBase (scalarBase base)) op)
  oneAway : (fullStack initial).Disjoint (BlsG1Add.Standard.ARM64.onePool (addBase (scalarBase base)))
  imageAway : ∀ i, (fullStack initial).Disjoint (BlsG1Add.Standard.ARM64.imageRegion (addBase (scalarBase base)) i)

theorem scalar_input_placement {again : Bool} {base : Word} {initial localState entered : State}
    (position : localState.sp = initial.sp - 432#64)
    (source : localState.readReg64 .x19 = initial.readReg64 .x0)
    (entry : ScalarEntered again base localState entered) :
    entryPoint entered = if again then slice (fullStack initial) 2096 144 else originalPoint initial := by
  unfold entryPoint
  rw [entry.src]
  cases again
  · simp only [Bool.false_eq_true, ↓reduceIte, source]
    rfl
  · exact scalar_stage_slice position true

theorem scalar_memory {again : Bool} {base : Word} {initial localState entered : State}
    (position : localState.sp = initial.sp - 432#64)
    (source : localState.readReg64 .x19 = initial.readReg64 .x0)
    (entry : ScalarEntered again base localState entered)
    (memory : ScalarMemory base initial localState)
    (aligned : (entered.readReg64 .x2).toNat % 8 = 0) :
    EntryMemory (scalarBase base) entered := by
  obtain ⟨stack, output, constant⟩ := scalar_placement position entry
  have point := scalar_input_placement position source entry
  have valid (offset bytes : Nat) (fits : offset + bytes ≤ 2384) (positive : 0 < bytes) :=
    slice_valid (fullStack initial) offset bytes memory.stackValid fits positive
  have inside (offset bytes : Nat) (fits : offset + bytes ≤ 2384) (positive : 0 < bytes) :=
    slice_inside (fullStack initial) offset bytes memory.stackValid fits positive
  have stackInside (a : Word) (h : (outerStack entered).Contains a) : (fullStack initial).Contains a :=
    inside 0 1952 (by decide) (by decide) a (stack ▸ h)
  have outInside (a : Word) (h : (entryOutput entered).Contains a) : (fullStack initial).Contains a := by
    rw [output] at h
    cases again
    · exact inside 2096 144 (by decide) (by decide) a h
    · exact inside 1952 144 (by decide) (by decide) a h
  refine ⟨stack.symm ▸ valid 0 1952 (by decide) (by decide), ?_, ?_, ?_, ?_, ?_,
    constant.symm ▸ memory.constantValid, ?_, ?_, ?_, ?_, ?_, ?_, ?_, aligned, ?_, ?_, ?_⟩
  · intro a h; rw [entry.mem]; exact memory.stackRead a (stackInside a h)
  · intro a h; rw [entry.mem]; exact memory.stackWrite a (stackInside a h)
  · rw [point]
    cases again
    · exact memory.inputValid
    · exact valid 2096 144 (by decide) (by decide)
  · intro a h
    rw [point] at h
    cases again
    · exact memory.inputAway a ⟨stackInside a h.1, h.2⟩
    · exact scalar_stack_disjoint initial memory.stackValid false a ⟨stack ▸ h.1, h.2⟩
  · intro a h
    rw [entry.mem]
    rw [point] at h
    cases again
    · exact memory.inputRead a h
    · exact memory.stackRead a (inside 2096 144 (by decide) (by decide) a h)
  · intro a h; exact memory.constantAway a ⟨stackInside a h.1, constant ▸ h.2⟩
  · intro a h; rw [entry.mem]; exact memory.constantRead a (constant ▸ h)
  · rw [output]
    cases again
    · exact valid 2096 144 (by decide) (by decide)
    · exact valid 1952 144 (by decide) (by decide)
  · intro a h
    exact scalar_stack_disjoint initial memory.stackValid again a ⟨stack ▸ h.1, output ▸ h.2⟩
  · intro a h
    rw [point] at h
    cases again
    · exact memory.inputAway a ⟨outInside a h.1, h.2⟩
    · exact scalar_stages_disjoint initial memory.stackValid a ⟨output ▸ h.1, h.2⟩
  · intro a h; exact memory.constantAway a ⟨outInside a h.1, constant ▸ h.2⟩
  · intro a h; rw [entry.mem]; exact memory.stackWrite a (outInside a h)
  · intro op a h; exact memory.poolAway op a ⟨outInside a h.1, h.2⟩
  · intro a h; exact memory.oneAway a ⟨outInside a h.1, h.2⟩
  · intro i a h; exact memory.imageAway i a ⟨outInside a h.1, h.2⟩

end Crypto.BlsG1InSubgroup.ARM64
