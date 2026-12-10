import Proofs.BlsG1InSubgroup.ARMFieldRegions

set_option maxRecDepth 14000

namespace Crypto.BlsG1InSubgroup.ARM64

open Arm64 (State)
open Crypto.Baseline
open Crypto.BlsFp12Conjugate (slice slice_inside slice_valid slices_disjoint)
open Crypto.BlsFpMul.ARM64.StandardCall (fieldRegion stackRegion leftAddr rightAddr resultAddr)

structure FieldMemory (base : Word) (initial current : State) : Prop where
  stackValid : (fullStack initial).Valid
  stackRead : ∀ a, (fullStack initial).Contains a → current.mem.canRead a 1 = true
  stackWrite : ∀ a, (fullStack initial).Contains a → current.mem.canWrite a 1 = true
  inputValid : (originalPoint initial).Valid
  inputAway : (fullStack initial).Disjoint (originalPoint initial)
  inputRead : ∀ a, (originalPoint initial).Contains a → current.mem.canRead a 1 = true
  betaValid : (betaLiteral base).Valid
  betaAway : (fullStack initial).Disjoint (betaLiteral base)
  betaRead : ∀ a, (betaLiteral base).Contains a → current.mem.canRead a 1 = true

structure FieldMemoryAtEntry (initial entered : State) : Prop where
  resultValid : (fieldRegion (resultAddr entered)).Valid
  leftValid : (fieldRegion (leftAddr entered)).Valid
  rightValid : (fieldRegion (rightAddr entered)).Valid
  stackValid : (stackRegion entered).Valid
  resultLeft : (fieldRegion (resultAddr entered)).Disjoint (fieldRegion (leftAddr entered))
  resultRight : (fieldRegion (resultAddr entered)).Disjoint (fieldRegion (rightAddr entered))
  stackLeft : (stackRegion entered).Disjoint (fieldRegion (leftAddr entered))
  stackRight : (stackRegion entered).Disjoint (fieldRegion (rightAddr entered))
  stackOutput : (stackRegion entered).Disjoint (fieldRegion (resultAddr entered))
  outputWithin : ∀ a, (fieldRegion (resultAddr entered)).Contains a → (fullStack initial).Contains a
  stackWithin : ∀ a, (stackRegion entered).Contains a → (fullStack initial).Contains a
  readLeft : ∀ a, (fieldRegion (leftAddr entered)).Contains a → entered.mem.canRead a 1 = true
  readRight : ∀ a, (fieldRegion (rightAddr entered)).Contains a → entered.mem.canRead a 1 = true
  writeOutput : ∀ a, (fieldRegion (resultAddr entered)).Contains a → entered.mem.canWrite a 1 = true
  readStack : ∀ a, (stackRegion entered).Contains a → entered.mem.canRead a 1 = true
  writeStack : ∀ a, (stackRegion entered).Contains a → entered.mem.canWrite a 1 = true

theorem field_memory {base : Word} {step : FieldStep} {site : Nat} {initial current entered : State}
    (member : (step, site) ∈ xCalls ++ yCalls)
    (position : current.sp = initial.sp - 432#64)
    (source : current.readReg64 .x19 = initial.readReg64 .x0)
    (entry : FieldEntered step site base current entered)
    (memory : FieldMemory base initial current) :
    FieldMemoryAtEntry initial entered := by
  have layout := List.all_eq_true.mp field_local_layout (step, site) member
  have fits := List.all_eq_true.mp operand_fits (step, site) member
  have leftFit : operandFits step.left = true := (Bool.and_eq_true_iff.mp fits).1
  have rightFit : operandFits step.right = true := (Bool.and_eq_true_iff.mp fits).2
  have resultFit : step.result.toNat + 48 ≤ 336 :=
    of_decide_eq_true (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp layout).1).1
  have leftApart : localDisjoint step.result step.left = true :=
    (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp layout).1).2
  have rightApart : localDisjoint step.result step.right = true := (Bool.and_eq_true_iff.mp layout).2
  have resultExtent : (1952 + step.result.toNat) + 48 ≤ (fullStack initial).bytes := by
    change _ ≤ 2384
    omega
  have stackExtent : 1920 + 32 ≤ (fullStack initial).bytes := by change 1952 ≤ 2384; decide
  have left : fieldRegion (leftAddr entered) = operandRegion base initial step.left := by
    unfold leftAddr
    rw [entry.left]
    exact operand_placement _ position source
  have right : fieldRegion (rightAddr entered) = operandRegion base initial step.right := by
    unfold rightAddr
    rw [entry.right]
    exact operand_placement _ position source
  have output : fieldRegion (resultAddr entered) = slice (fullStack initial) (1952 + step.result.toNat) 48 := by
    unfold resultAddr
    rw [entry.dst]
    exact local_field position _
  have stack := field_stack (entry.sp.trans position)
  have outputInside (a : Word) (h : (fieldRegion (resultAddr entered)).Contains a) :
      (fullStack initial).Contains a :=
    slice_inside _ _ _ memory.stackValid resultExtent (by decide) a (output ▸ h)
  have stackInside (a : Word) (h : (stackRegion entered).Contains a) : (fullStack initial).Contains a :=
    slice_inside _ _ _ memory.stackValid stackExtent (by decide) a (stack ▸ h)
  have operandFacts (op : Operand) (fit : operandFits op = true) :=
    operand_read op fit memory.stackValid memory.inputValid memory.betaValid
      memory.stackRead memory.inputRead memory.betaRead
  refine ⟨output.symm ▸ slice_valid _ _ _ memory.stackValid resultExtent (by decide),
    left.symm ▸ (operandFacts _ leftFit).1, right.symm ▸ (operandFacts _ rightFit).1,
    stack.symm ▸ slice_valid _ _ _ memory.stackValid stackExtent (by decide),
    ?_, ?_, ?_, ?_, ?_, outputInside, stackInside, ?_, ?_, ?_, ?_, ?_⟩
  · rw [output, left]
    exact result_operand_disjoint _ _ resultFit leftApart memory.stackValid memory.inputValid
      leftFit memory.inputAway memory.betaAway
  · rw [output, right]
    exact result_operand_disjoint _ _ resultFit rightApart memory.stackValid memory.inputValid
      rightFit memory.inputAway memory.betaAway
  · rw [stack, left]
    exact stack_operand_disjoint _ leftFit memory.stackValid memory.inputValid memory.inputAway memory.betaAway
  · rw [stack, right]
    exact stack_operand_disjoint _ rightFit memory.stackValid memory.inputValid memory.inputAway memory.betaAway
  · rw [stack, output]
    exact slices_disjoint _ _ _ _ _ memory.stackValid (by omega) resultExtent (by decide) (by decide)
  · intro a h; rw [entry.mem]; exact (operandFacts _ leftFit).2 a (left ▸ h)
  · intro a h; rw [entry.mem]; exact (operandFacts _ rightFit).2 a (right ▸ h)
  · intro a h; rw [entry.mem]; exact memory.stackWrite a (outputInside a h)
  · intro a h; rw [entry.mem]; exact memory.stackRead a (stackInside a h)
  · intro a h; rw [entry.mem]; exact memory.stackWrite a (stackInside a h)

end Crypto.BlsG1InSubgroup.ARM64
