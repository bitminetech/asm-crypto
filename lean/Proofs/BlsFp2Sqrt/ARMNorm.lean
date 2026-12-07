import Proofs.BlsFp2Sqrt.ARMValues
import Proofs.BlsFp2Sqrt.ARMComparePublic

namespace Crypto.BlsFp2Sqrt.ARM64

open Arm64 Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.BlsFpNeg (modulus)
open Crypto.BlsFp6Mul (fromFp toFp)
open Crypto.BlsFpSqrt (fromFp_canonical)
open Crypto.BlsG1Add.ARM64 (boolWord)
open EthLib.Cryptography.Bls (Fp)

private def squareReal : CallSite := ⟨56, .multiply, .work 1, .input 0, some (.input 0), false⟩
private def squareImag : CallSite := ⟨72, .multiply, .work 0, .input 1, some (.input 1), false⟩
private def sumNorm : CallSite := ⟨88, .addition, .work 1, .work 1, some (.work 0), false⟩
private def powNorm : CallSite := ⟨104, .power, .work 0, .work 1, some .sqrtExponent, false⟩
private def sqrNorm : CallSite := ⟨120, .multiply, .work 2, .work 0, some (.work 0), false⟩

theorem reduced_eq (v : Nat) (x : Fp) (value : v = fromFp x) : v < modulus :=
  value.symm ▸ fromFp_canonical x

def norm (s : State) : Fp := normValue (inputPair s)
def sqrtNorm (s : State) : Fp := power (norm s)

structure NormComputed {base : Address} (c : Invocation base) (s : State) : Prop where
  next : Cursor base c.cpu s 172
  squareRoot : workValue c.cpu s 0 = fromFp (sqrtNorm c.cpu)
  success : s.readReg64 .x21 = boolWord ((sqrtNorm c.cpu * sqrtNorm c.cpu).beq (norm c.cpu))

private theorem squares_coefficient {base : Address} (c : Invocation base) {s : State}
    (ctx : Context base c.cpu s) (i : Fin 2) :
    Crypto.BlsFpMul.referenceValue
      (BlsFp2Mul.fieldValue s.mem ((Pointer.input i).address base c.cpu))
      (BlsFp2Mul.fieldValue s.mem ((Pointer.input i).address base c.cpu)) =
      fromFp (inputFp c.cpu i * inputFp c.cpu i) := by
  rw [operand_eq c ctx i]
  exact mul_value _ _

set_option maxRecDepth 18000 in
set_option maxHeartbeats 9500000 in
theorem norm_pair {base : Address} (c d : Invocation base) {s t : State}
    (left : Cursor base c.cpu s 44) (right : Cursor base d.cpu t 44)
    (layout : SameLayout c.cpu d.cpu) :
    ∃ s' t' events, events.length ≤ 233000 ∧ LinkedExecution (imageAt base) s events s' ∧ LinkedExecution (imageAt base) t events t' ∧
      NormComputed c s' ∧ NormComputed d t' := by
  have realS : rightValue base c.cpu s squareReal = fromFp (inputFp c.cpu 0) := operand_eq c left.context 0
  have realT : rightValue base d.cpu t squareReal = fromFp (inputFp d.cpu 0) := operand_eq d right.context 0
  obtain ⟨s₁, t₁, a, aCount, aS, aT, vS, vT⟩ := product_stage_pair c d squareReal
    (by decide +kernel) rfl 1 rfl (.inr rfl) left right layout
    (reduced_eq _ _ realS) (reduced_eq _ _ realT)
  have sqRealS : workValue c.cpu s₁ 1 = fromFp (inputFp c.cpu 0 * inputFp c.cpu 0) :=
    vS.valueStored.trans (squares_coefficient c left.context 0)
  have sqRealT : workValue d.cpu t₁ 1 = fromFp (inputFp d.cpu 0 * inputFp d.cpu 0) :=
    vT.valueStored.trans (squares_coefficient d right.context 0)
  have imagS : rightValue base c.cpu s₁ squareImag = fromFp (inputFp c.cpu 1) := operand_eq c vS.atNext.context 1
  have imagT : rightValue base d.cpu t₁ squareImag = fromFp (inputFp d.cpu 1) := operand_eq d vT.atNext.context 1
  obtain ⟨s₂, t₂, b, bCount, bS, bT, wS, wT⟩ := product_stage_pair c d squareImag
    (by decide +kernel) rfl 0 rfl (.inr rfl) vS.atNext vT.atNext layout
    (reduced_eq _ _ imagS) (reduced_eq _ _ imagT)
  have sqImagS : workValue c.cpu s₂ 0 = fromFp (inputFp c.cpu 1 * inputFp c.cpu 1) :=
    wS.valueStored.trans (squares_coefficient c vS.atNext.context 1)
  have sqImagT : workValue d.cpu t₂ 0 = fromFp (inputFp d.cpu 1 * inputFp d.cpu 1) :=
    wT.valueStored.trans (squares_coefficient d vT.atNext.context 1)
  have sqRealS' := (work_saved c wS (other := 1) (by decide)).trans sqRealS
  have sqRealT' := (work_saved d wT (other := 1) (by decide)).trans sqRealT
  obtain ⟨s₃, t₃, h, hCount, hS, hT, nS, nT⟩ := addition_stage_pair c d sumNorm
    (by decide +kernel) rfl 1 rfl (.inr rfl) wS.atNext wT.atNext layout
    (reduced_eq _ _ sqRealS') (reduced_eq _ _ sqImagS) (reduced_eq _ _ sqRealT') (reduced_eq _ _ sqImagT)
  have norm_one (k : Invocation base) {x y : State}
      (a : workValue k.cpu x 1 = fromFp (inputFp k.cpu 0 * inputFp k.cpu 0))
      (b : workValue k.cpu x 0 = fromFp (inputFp k.cpu 1 * inputFp k.cpu 1))
      (result : Updated base k.cpu x y sumNorm.offset 1
        ((leftValue base k.cpu x sumNorm + rightValue base k.cpu x sumNorm) % modulus)) :
      workValue k.cpu y 1 = fromFp (norm k.cpu) := by
    change _ = _
    have eq : workValue k.cpu y 1 = (workValue k.cpu x 1 + workValue k.cpu x 0) % modulus :=
      result.valueStored
    rw [eq, a, b, add_value]
    rfl
  have normS := norm_one c sqRealS' sqImagS nS
  have normT := norm_one d sqRealT' sqImagT nT
  obtain ⟨s₄, t₄, p, pCount, pS, pT, rS, rT⟩ := power_stage_pair c d powNorm
    (by decide +kernel) rfl nS.atNext nT.atNext layout 0 1 rfl rfl rfl (by decide)
    (reduced_eq _ _ normS) (reduced_eq _ _ normT)
  have root_one (k : Invocation base) {x y : State}
      (a : workValue k.cpu x 1 = fromFp (norm k.cpu))
      (result : Updated base k.cpu x y powNorm.offset 0 (fromFp (power (toFp (leftValue base k.cpu x powNorm))))) :
      workValue k.cpu y 0 = fromFp (sqrtNorm k.cpu) := by
    have eq : workValue k.cpu y 0 = fromFp (power (toFp (workValue k.cpu x 1))) := result.valueStored
    rw [eq, a, roundtrip]
    rfl
  have rootS := root_one c normS rS
  have rootT := root_one d normT rT
  obtain ⟨s₅, t₅, q, qCount, qS, qT, kS, kT⟩ := product_stage_pair c d sqrNorm
    (by decide +kernel) rfl 2 rfl (.inr rfl) rS.atNext rT.atNext layout
    (reduced_eq _ _ rootS) (reduced_eq _ _ rootT)
  have squared_one (k : Invocation base) {x y : State}
      (root : workValue k.cpu x 0 = fromFp (sqrtNorm k.cpu))
      (result : Updated base k.cpu x y sqrNorm.offset 2
        (BlsFpMul.referenceValue (leftValue base k.cpu x sqrNorm) (rightValue base k.cpu x sqrNorm))) :
      workValue k.cpu y 2 = fromFp (sqrtNorm k.cpu * sqrtNorm k.cpu) := by
    have eq : workValue k.cpu y 2 = BlsFpMul.referenceValue (workValue k.cpu x 0) (workValue k.cpu x 0) :=
      result.valueStored
    rw [eq, root, mul_value]
  have matchS := squared_one c rootS kS
  have matchT := squared_one d rootT kT
  obtain ⟨cmp, cmpCount, cmpS, cmpT, checkedS, checkedT⟩ := compare_paired c d .norm kS.atNext kT.atNext layout
  have true_flag (k : Invocation base) {x : State} (done : CompareDone k .norm x)
      (normHeld : workValue k.cpu x 1 = fromFp (norm k.cpu))
      (sq : workValue k.cpu x 2 = fromFp (sqrtNorm k.cpu * sqrtNorm k.cpu)) :
      ((Comparison.norm).done x).readReg64 .x21 = boolWord ((sqrtNorm k.cpu * sqrtNorm k.cpu).beq (norm k.cpu)) := by
    have exactFlag : ((Comparison.norm).done x).readReg64 .x21 =
      boolWord (workValue k.cpu x 2 == workValue k.cpu x 1) := done.value
    rw [exactFlag, normHeld, sq]
    apply congrArg boolWord
    apply Bool.eq_iff_iff.mpr
    exact ⟨fun h => (equal_value _ _).mp (beq_iff_eq.mp h),
      fun h => beq_iff_eq.mpr ((equal_value _ _).mpr h)⟩
  have normS' := (work_saved c kS (other := 1) (by decide)).trans
    ((work_saved c rS (other := 1) (by decide)).trans normS)
  have normT' := (work_saved d kT (other := 1) (by decide)).trans
    ((work_saved d rT (other := 1) (by decide)).trans normT)
  have kept (k : Invocation base) {x : State} (done : CompareDone k .norm x) :
      workValue k.cpu ((Comparison.norm).done x) 0 = workValue k.cpu x 0 :=
    congrArg (fun m => BlsFp2Mul.fieldValue m (slot k.cpu 0).base) done.memory
  have budget : (((((a ++ b) ++ h) ++ p) ++ q) ++ cmp).length ≤ 233000 := by
    simp only [List.length_append]
    omega
  exact ⟨_, _, _, budget, ((((aS.append bS).append hS).append pS).append qS).append cmpS,
    ((((aT.append bT).append hT).append pT).append qT).append cmpT,
    ⟨checkedS.next, (kept c checkedS).trans ((work_saved c kS (other := 0) (by decide)).trans rootS),
      true_flag c checkedS normS' matchS⟩,
    ⟨checkedT.next, (kept d checkedT).trans ((work_saved d kT (other := 0) (by decide)).trans rootT),
      true_flag d checkedT normT' matchT⟩⟩

end Crypto.BlsFp2Sqrt.ARM64
