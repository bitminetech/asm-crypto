import Proofs.BlsG1InSubgroup.ARMFieldStageFrame
import Proofs.BlsG1InSubgroup.ARMComparison
import Reference.BlsFpSqrt

set_option maxRecDepth 15000
set_option maxHeartbeats 9000000

namespace Crypto.BlsG1InSubgroup.ARM64

open Arm64 (State)
open Crypto.Baseline
open Crypto.BlsFp2Mul (fieldRegion fieldValue read_field_agree)
open Crypto.BlsFp12Conjugate (slice_inside slice_valid slices_disjoint)
open Crypto.BlsFp6Mul (fromFp toFp)
open EthLib.Cryptography.Bls (Fp)
open scoped EthLib.Cryptography.Bls.Fp

def Operand.slot (o : Operand) : Prop := operandFits o = true ∧
  match o with
  | .stack offset => offset.toNat % 48 = 0
  | _ => True

def Realizes (base : Word) (s : State) (v : Values) : Prop :=
  ∀ operand, operand.slot → ∀ value, v operand = some value →
    fieldValue s.mem (operand.location base s) = fromFp value

theorem step_slots {step : FieldStep} {site : Nat}
    (member : (step, site) ∈ xCalls ++ yCalls) :
    step.left.slot ∧ step.right.slot ∧ (Operand.stack step.result).slot := by
  simp only [xCalls, yCalls, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil,
    or_false, Prod.mk.injEq] at member
  rcases member with h | h | h | h | h | h | h | h | h | h <;>
    obtain ⟨rfl, rfl⟩ := h <;> simp only [Operand.slot, operandFits] <;> decide +kernel

private theorem aligned_slots_disjoint {initial current : State}
    (position : current.sp = initial.sp - 432#64) (valid : (fullStack initial).Valid)
    {a b : BitVec 12} (different : a ≠ b)
    (left : (Operand.stack a).slot) (right : (Operand.stack b).slot) :
    (fieldRegion (current.sp + a.zeroExtend 64)).Disjoint (fieldRegion (current.sp + b.zeroExtend 64)) := by
  have placeA : fieldRegion (current.sp + a.zeroExtend 64) = _ := local_field position a
  have placeB : fieldRegion (current.sp + b.zeroExtend 64) = _ := local_field position b
  rw [placeA, placeB]
  have aFits : a.toNat + 48 ≤ 336 := of_decide_eq_true left.1
  have bFits : b.toNat + 48 ≤ 336 := of_decide_eq_true right.1
  have aMod := left.2
  have bMod := right.2
  change a.toNat % 48 = 0 at aMod
  change b.toNat % 48 = 0 at bMod
  have differing : a.toNat ≠ b.toNat := fun h => different (BitVec.eq_of_toNat_eq h)
  by_cases order : a.toNat < b.toNat
  · exact slices_disjoint _ _ _ _ _ valid (by omega) (by change _ ≤ 2384; omega) (by decide) (by decide)
  · intro addr overlap
    exact slices_disjoint (fullStack initial) (1952+b.toNat) 48 (1952+a.toNat) 48 valid
      (by omega) (by change _ ≤ 2384; omega) (by decide) (by decide) addr overlap.symm

private theorem same_location {base : Word} {s t : State} {step : FieldStep} {site : Nat}
    (facts : FieldStageResult step site base s t) (operand : Operand) :
    operand.location base t = operand.location base s := by
  cases operand <;> simp [Operand.location, facts.sp, facts.input]

private theorem decode_canonical (value : Fp) : toFp (fromFp value) = value :=
  BlsFpSqrt.fromFp_injective (BlsFpSqrt.from_toFp _ value.lt)

theorem stored_field_stage {base : Word} {initial s t : State} {step : FieldStep} {site : Nat}
    (position : s.sp = initial.sp - 432#64) (source : s.readReg64 .x19 = initial.readReg64 .x0)
    (memory : FieldMemory base initial s) (member : (step, site) ∈ xCalls ++ yCalls)
    (done : FieldStageResult step site base s t) {values : Values} (known : Realizes base s values)
    {a b : Fp} (left : values step.left = some a) (right : values step.right = some b) :
    Realizes base t (setValue values step.result (step.field a b)) := by
  obtain ⟨leftSlot, rightSlot, outSlot⟩ := step_slots member
  have computed : fieldValue t.mem (s.sp + step.result.zeroExtend 64) =
      fromFp (step.field a b) := by
    rw [done.value, known _ leftSlot a left, known _ rightSlot b right,
      decode_canonical, decode_canonical]
  intro operand slot want recognized
  rw [same_location done]
  by_cases overwritten : ∃ off, operand = .stack off ∧ off = step.result
  · obtain ⟨off, rfl, rfl⟩ := overwritten
    simp only [setValue, if_true, Option.some.injEq] at recognized
    rw [← recognized]
    exact computed
  · have unchanged : values operand = some want := by
      cases operand with
      | input => exact recognized
      | beta => exact recognized
      | stack off =>
        have different : off ≠ step.result := fun h => overwritten ⟨off, rfl, h⟩
        simpa only [setValue, if_neg different] using recognized
    have placed : fieldRegion (operand.location base s) = operandRegion base initial operand :=
      operand_placement operand position source
    have ⟨valid,_⟩ := operand_read operand slot.1 memory.stackValid memory.inputValid memory.betaValid
      memory.stackRead memory.inputRead memory.betaRead
    have bytes : BlsFpNeg.ARM64.readWords t.mem (operand.location base s) =
        BlsFpNeg.ARM64.readWords s.mem (operand.location base s) := by
      apply read_field_agree _ (placed.symm ▸ valid)
      intro byte permitted
      apply done.frame byte
      · intro overwrite
        have outFits : step.result.toNat + 48 ≤ 336 := of_decide_eq_true outSlot.1
        have outPlace : fieldRegion (s.sp + step.result.zeroExtend 64) = _ := local_field position step.result
        have owned : (fullStack initial).Contains byte :=
          slice_inside _ _ _ memory.stackValid (by change _ ≤ 2384; omega) (by decide) byte (outPlace ▸ overwrite)
        cases operand with
        | input off =>
          rw [placed] at permitted
          have fits : off.toNat + 48 ≤ 144 := of_decide_eq_true slot.1
          exact memory.inputAway byte ⟨owned, slice_inside _ _ _ memory.inputValid fits (by decide) byte permitted⟩
        | beta =>
          rw [placed] at permitted
          exact memory.betaAway byte ⟨owned, permitted⟩
        | stack off =>
          have neq : step.result ≠ off := fun h => overwritten ⟨off, rfl, h.symm⟩
          exact aligned_slots_disjoint position memory.stackValid neq outSlot slot byte ⟨overwrite, permitted⟩
      · intro overwrite
        have spill : fieldScratch s = _ := field_stack position
        rw [spill] at overwrite
        exact stack_operand_disjoint operand slot.1 memory.stackValid memory.inputValid memory.inputAway
          memory.betaAway byte ⟨overwrite, placed ▸ permitted⟩
    unfold fieldValue
    rw [bytes]
    exact known operand slot want unchanged

end Crypto.BlsG1InSubgroup.ARM64
