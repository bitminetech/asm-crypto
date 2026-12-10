import Proofs.BlsG1InSubgroup.ARMWrapperRegions
import Proofs.BlsG1InSubgroup.ARMWrapperFieldCall
import Proofs.BlsFpMul.ARMStandardAuthority

set_option maxRecDepth 13000

namespace Crypto.BlsG1InSubgroup.ARM64

open Arm64 (State)
open Crypto.Baseline
open Crypto.BlsFp12Conjugate (slice slice_inside slice_valid slices_disjoint)
open Crypto.BlsFpMul.ARM64.StandardCall (fieldRegion stackRegion)
open Crypto.BlsG1InSubgroup.Image (arm64BetaDelta)

theorem local_base {initial current : State} (position : current.sp = initial.sp - 432#64) :
    current.sp = (fullStack initial).base + 1952#64 := by
  rw [position]
  change initial.sp - 432#64 = (initial.sp - 2384#64) + 1952#64
  generalize initial.sp = sp
  bv_decide

private theorem widen_offset (offset : BitVec 12) :
    offset.zeroExtend 64 = BitVec.ofNat 64 offset.toNat := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.zeroExtend_eq_setWidth, BitVec.toNat_setWidth_of_le (by decide), BitVec.toNat_ofNat]
  exact (Nat.mod_eq_of_lt (BitVec.toNat_lt_twoPow_of_le (by decide : 12 ≤ 64))).symm

theorem local_field {initial current : State} (position : current.sp = initial.sp - 432#64)
    (offset : BitVec 12) :
    fieldRegion (current.sp + offset.zeroExtend 64) = slice (fullStack initial) (1952 + offset.toNat) 48 := by
  rw [local_base position]
  unfold fieldRegion slice
  rw [BitVec.ofNat_add, BitVec.add_assoc, widen_offset]

theorem field_stack {initial current : State} (position : current.sp = initial.sp - 432#64) :
    stackRegion current = slice (fullStack initial) 1920 32 := by
  unfold stackRegion BlsFpMul.ARM64.frameAddress
  rw [position]
  change (⟨initial.sp - 432#64 - 32#64,32⟩ : Region) = ⟨initial.sp - 2384#64 + 1920#64,32⟩
  congr 1
  generalize initial.sp = sp
  bv_decide

def operandRegion (base : Word) (initial : State) : Operand → Region
  | .input offset => slice (originalPoint initial) offset.toNat 48
  | .stack offset => slice (fullStack initial) (1952 + offset.toNat) 48
  | .beta => betaLiteral base

theorem operand_placement {base : Word} {initial current : State} (op : Operand)
    (position : current.sp = initial.sp - 432#64)
    (source : current.readReg64 .x19 = initial.readReg64 .x0) :
    fieldRegion (op.location base current) = operandRegion base initial op := by
  cases op with
  | input offset =>
    simp only [Operand.location, operandRegion, originalPoint, BlsG1Double.pointRegion, fieldRegion, slice, source, widen_offset]
  | stack offset => exact local_field position offset
  | beta => rfl

def operandFits : Operand → Bool
  | .input offset => offset.toNat + 48 ≤ 144
  | .stack offset => offset.toNat + 48 ≤ 336
  | .beta => true

theorem operand_fits :
    (xCalls ++ yCalls).all (fun (step, _) =>
      operandFits step.left && operandFits step.right) = true := by
  decide +kernel

theorem operand_read {base : Word} {initial current : State} (op : Operand)
    (fits : operandFits op = true) (validStack : (fullStack initial).Valid)
    (validInput : (originalPoint initial).Valid) (validBeta : (betaLiteral base).Valid)
    (readStack : ∀ a, (fullStack initial).Contains a → current.mem.canRead a 1 = true)
    (readInput : ∀ a, (originalPoint initial).Contains a → current.mem.canRead a 1 = true)
    (readBeta : ∀ a, (betaLiteral base).Contains a → current.mem.canRead a 1 = true) :
    (operandRegion base initial op).Valid ∧
      ∀ a, (operandRegion base initial op).Contains a → current.mem.canRead a 1 = true := by
  cases op with
  | input offset =>
    have f : offset.toNat + 48 ≤ 144 := of_decide_eq_true fits
    exact ⟨slice_valid _ _ _ validInput f (by decide),
      fun a h => readInput a (slice_inside _ _ _ validInput f (by decide) a h)⟩
  | stack offset =>
    have f : offset.toNat + 48 ≤ 336 := of_decide_eq_true fits
    have extent : (1952 + offset.toNat) + 48 ≤ (fullStack initial).bytes := by
      change _ ≤ 2384
      omega
    exact ⟨slice_valid _ _ _ validStack extent (by decide),
      fun a h => readStack a (slice_inside _ _ _ validStack extent (by decide) a h)⟩
  | beta => exact ⟨validBeta, readBeta⟩

theorem stack_operand_disjoint {base : Word} {initial : State} (op : Operand)
    (fits : operandFits op = true) (validStack : (fullStack initial).Valid)
    (validInput : (originalPoint initial).Valid)
    (inputAway : (fullStack initial).Disjoint (originalPoint initial))
    (betaAway : (fullStack initial).Disjoint (betaLiteral base)) :
    (slice (fullStack initial) 1920 32).Disjoint (operandRegion base initial op) := by
  have ins := slice_inside (fullStack initial) 1920 32 validStack (by change 1952 ≤ 2384; decide) (by decide)
  cases op with
  | input offset =>
    have f : offset.toNat + 48 ≤ 144 := of_decide_eq_true fits
    exact fun a h => inputAway a ⟨ins a h.1, slice_inside _ _ _ validInput f (by decide) a h.2⟩
  | stack offset =>
    have f : offset.toNat + 48 ≤ 336 := of_decide_eq_true fits
    exact slices_disjoint _ _ _ _ _ validStack (by omega) (by change _ ≤ 2384; omega)
      (by decide) (by decide)
  | beta => exact fun a h => betaAway a ⟨ins a h.1, h.2⟩

theorem result_operand_disjoint {base : Word} {initial : State} (result : BitVec 12) (op : Operand)
    (fit : result.toNat + 48 ≤ 336) (apart : localDisjoint result op = true)
    (validStack : (fullStack initial).Valid) (validInput : (originalPoint initial).Valid)
    (fits : operandFits op = true)
    (inputAway : (fullStack initial).Disjoint (originalPoint initial))
    (betaAway : (fullStack initial).Disjoint (betaLiteral base)) :
    (slice (fullStack initial) (1952 + result.toNat) 48).Disjoint (operandRegion base initial op) := by
  have extent : (1952 + result.toNat) + 48 ≤ (fullStack initial).bytes := by
    change _ ≤ 2384
    omega
  have ins := slice_inside (fullStack initial) _ 48 validStack extent (by decide)
  cases op with
  | input offset =>
    have f : offset.toNat + 48 ≤ 144 := of_decide_eq_true fits
    exact fun a h => inputAway a ⟨ins a h.1, slice_inside _ _ _ validInput f (by decide) a h.2⟩
  | stack offset =>
    have fitOffset : offset.toNat + 48 ≤ 336 := of_decide_eq_true fits
    have sep : result.toNat + 48 ≤ offset.toNat ∨ offset.toNat + 48 ≤ result.toNat := by
      exact Bool.or_eq_true_iff.mp (Bool.and_eq_true_iff.mp apart).2 |>.imp of_decide_eq_true of_decide_eq_true
    rcases sep with before | after
    · exact slices_disjoint _ _ _ _ _ validStack (by omega) (by change _ ≤ 2384; omega) (by decide) (by decide)
    · exact fun a h => slices_disjoint _ (1952 + offset.toNat) 48 (1952 + result.toNat) 48 validStack
        (by omega) extent (by decide) (by decide) a h.symm
  | beta => exact fun a h => betaAway a ⟨ins a h.1, h.2⟩

end Crypto.BlsG1InSubgroup.ARM64
