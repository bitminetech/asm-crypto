import Proofs.BlsFp2Sqrt.ARMNorm
import Proofs.BlsFp2Sqrt.ARMDeltaStage

namespace Crypto.BlsFp2Sqrt.ARM64

open Arm64 Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.BlsFpNeg (modulus)
open Crypto.BlsFp6Mul (fromFp toFp)
open Crypto.BlsG1Add.ARM64 (boolWord)
open EthLib.Cryptography.Bls (Fp)

private def preDelta : CallSite := ⟨184, .addition, .work 1, .input 0, some (.work 0), false⟩
private def halfDelta : CallSite := ⟨200, .multiply, .work 1, .work 1, none, true⟩
private def powDelta : CallSite := ⟨284, .power, .work 2, .work 1, some .sqrtExponent, false⟩
private def sqrDelta : CallSite := ⟨300, .multiply, .work 0, .work 2, some (.work 2), false⟩

def delta (s : State) : Fp := realOrDelta (inputPair s) (sqrtNorm s)
def realCandidate (s : State) : Fp := power (delta s)

structure RootComputed {base : Address} (c : Invocation base) (s : State) : Prop where
  next : Cursor base c.cpu s 352
  root : workValue c.cpu s 2 = fromFp (realCandidate c.cpu)
  orient : s.readReg64 .x22 = boolWord ((realCandidate c.cpu * realCandidate c.cpu).beq (delta c.cpu))
  success : s.readReg64 .x21 = boolWord ((sqrtNorm c.cpu * sqrtNorm c.cpu).beq (norm c.cpu))

set_option maxRecDepth 18000 in
set_option maxHeartbeats 9500000 in
theorem root_pair {base : Address} (c d : Invocation base) {s t : State}
    (left : NormComputed c s) (right : NormComputed d t) (layout : SameLayout c.cpu d.cpu) :
    ∃ s' t' events, events.length ≤ 233000 ∧ LinkedExecution (imageAt base) s events s' ∧ LinkedExecution (imageAt base) t events t' ∧
      RootComputed c s' ∧ RootComputed d t' := by
  have aS : leftValue base c.cpu s preDelta = fromFp (inputFp c.cpu 0) := operand_eq c left.next.context 0
  have aT : leftValue base d.cpu t preDelta = fromFp (inputFp d.cpu 0) := operand_eq d right.next.context 0
  obtain ⟨s₁, t₁, a, aCount, pathS, pathT, sumS, sumT⟩ := addition_stage_pair c d preDelta
    (by decide +kernel) rfl 1 rfl (.inr rfl) left.next right.next layout
    (reduced_eq _ _ aS) (reduced_eq _ _ left.squareRoot) (reduced_eq _ _ aT) (reduced_eq _ _ right.squareRoot)
  have sum_one (k : Invocation base) {u v : State}
      (arg : leftValue base k.cpu u preDelta = fromFp (inputFp k.cpu 0))
      (root : workValue k.cpu u 0 = fromFp (sqrtNorm k.cpu))
      (update : Updated base k.cpu u v preDelta.offset 1
        ((leftValue base k.cpu u preDelta + rightValue base k.cpu u preDelta) % modulus)) :
      workValue k.cpu v 1 = fromFp (inputFp k.cpu 0 + sqrtNorm k.cpu) := by
    have eq : workValue k.cpu v 1 = (leftValue base k.cpu u preDelta + workValue k.cpu u 0) % modulus :=
      update.valueStored
    rw [eq, arg, root, add_value]
  have sumValueS := sum_one c aS left.squareRoot sumS
  have sumValueT := sum_one d aT right.squareRoot sumT
  have hS : rightValue base c.cpu s₁ halfDelta = fromFp ((Fp.ofNat 2).inverse) := half_value c sumS.atNext.context
  have hT : rightValue base d.cpu t₁ halfDelta = fromFp ((Fp.ofNat 2).inverse) := half_value d sumT.atNext.context
  obtain ⟨s₂, t₂, h, hCount, halfS, halfT, mulS, mulT⟩ := product_stage_pair c d halfDelta
    (by decide +kernel) rfl 1 rfl (.inl rfl) sumS.atNext sumT.atNext layout
    (reduced_eq _ _ hS) (reduced_eq _ _ hT)
  have half_one (k : Invocation base) {u v : State}
      (summed : workValue k.cpu u 1 = fromFp (inputFp k.cpu 0 + sqrtNorm k.cpu))
      (arg : rightValue base k.cpu u halfDelta = fromFp ((Fp.ofNat 2).inverse))
      (update : Updated base k.cpu u v halfDelta.offset 1
        (BlsFpMul.referenceValue (leftValue base k.cpu u halfDelta) (rightValue base k.cpu u halfDelta))) :
      workValue k.cpu v 1 = fromFp ((inputFp k.cpu 0 + sqrtNorm k.cpu) * (Fp.ofNat 2).inverse) := by
    have eq : workValue k.cpu v 1 = BlsFpMul.referenceValue
        (workValue k.cpu u 1) (rightValue base k.cpu u halfDelta) := update.valueStored
    rw [eq, summed, arg, mul_value]
  have halfValueS := half_one c sumValueS hS mulS
  have halfValueT := half_one d sumValueT hT mulT
  obtain ⟨choice, choiceCount, choiceS, choiceT, deltaS, deltaT⟩ := delta_pair c d mulS.atNext mulT.atNext layout
  have choose (k : Invocation base) {u : State} (decision : DeltaComputed k u)
      (candidate : workValue k.cpu u 1 = fromFp ((inputFp k.cpu 0 + sqrtNorm k.cpu) * (Fp.ofNat 2).inverse)) :
      workValue k.cpu (deltaDone u) 1 = fromFp (delta k.cpu) := by
    rw [decision.value, candidate]
    unfold delta realOrDelta inputPair
    dsimp only
    split <;> rfl
  have uS := choose c deltaS halfValueS
  have uT := choose d deltaT halfValueT
  obtain ⟨s₃, t₃, p, pCount, powS, powT, candS, candT⟩ := power_stage_pair c d powDelta
    (by decide +kernel) rfl deltaS.next deltaT.next layout 2 1 rfl rfl rfl (by decide)
    (reduced_eq _ _ uS) (reduced_eq _ _ uT)
  have cand_one (k : Invocation base) {u v : State}
      (actual : workValue k.cpu u 1 = fromFp (delta k.cpu))
      (update : Updated base k.cpu u v powDelta.offset 2 (fromFp (power (toFp (leftValue base k.cpu u powDelta))))) :
      workValue k.cpu v 2 = fromFp (realCandidate k.cpu) := by
    have eq : workValue k.cpu v 2 = fromFp (power (toFp (workValue k.cpu u 1))) := update.valueStored
    rw [eq, actual, roundtrip]
    rfl
  have actualS := cand_one c uS candS
  have actualT := cand_one d uT candT
  obtain ⟨s₄, t₄, k, kCount, squareS, squareT, cmpS, cmpT⟩ := product_stage_pair c d sqrDelta
    (by decide +kernel) rfl 0 rfl (.inr rfl) candS.atNext candT.atNext layout
    (reduced_eq _ _ actualS) (reduced_eq _ _ actualT)
  have square_one (k : Invocation base) {u v : State}
      (actual : workValue k.cpu u 2 = fromFp (realCandidate k.cpu))
      (update : Updated base k.cpu u v sqrDelta.offset 0
        (BlsFpMul.referenceValue (leftValue base k.cpu u sqrDelta) (rightValue base k.cpu u sqrDelta))) :
      workValue k.cpu v 0 = fromFp (realCandidate k.cpu * realCandidate k.cpu) := by
    have eq : workValue k.cpu v 0 = BlsFpMul.referenceValue (workValue k.cpu u 2) (workValue k.cpu u 2) :=
      update.valueStored
    rw [eq, actual, mul_value]
  have squareValS := square_one c actualS cmpS
  have squareValT := square_one d actualT cmpT
  obtain ⟨check, checkCount, compareS, compareT, checkedS, checkedT⟩ := compare_paired c d .delta cmpS.atNext cmpT.atNext layout
  have orientation (k : Invocation base) {s : State} (checked : CompareDone k .delta s)
      (square : workValue k.cpu s 0 = fromFp (realCandidate k.cpu * realCandidate k.cpu))
      (target : workValue k.cpu s 1 = fromFp (delta k.cpu)) :
      ((Comparison.delta).done s).readReg64 .x22 = boolWord ((realCandidate k.cpu * realCandidate k.cpu).beq (delta k.cpu)) := by
    have flag : ((Comparison.delta).done s).readReg64 .x22 =
        boolWord (workValue k.cpu s 0 == workValue k.cpu s 1) := checked.value
    rw [flag, square, target]
    apply congrArg boolWord
    apply Bool.eq_iff_iff.mpr
    exact ⟨fun h => (equal_value _ _).mp (beq_iff_eq.mp h), fun h => beq_iff_eq.mpr ((equal_value _ _).mpr h)⟩
  have deltaValueS := (work_saved c cmpS (other := 1) (by decide)).trans
    ((work_saved c candS (other := 1) (by decide)).trans uS)
  have deltaValueT := (work_saved d cmpT (other := 1) (by decide)).trans
    ((work_saved d candT (other := 1) (by decide)).trans uT)
  have real_one (k : Invocation base) {s : State} (checked : CompareDone k .delta s) :
      workValue k.cpu ((Comparison.delta).done s) 2 = workValue k.cpu s 2 :=
    congrArg (fun m => BlsFp2Mul.fieldValue m (slot k.cpu 2).base) checked.memory
  have flagS := (checkedS.kept 0 (by decide)).trans
    (cmpS.norm.trans (candS.norm.trans (deltaS.norm.trans (mulS.norm.trans (sumS.norm.trans left.success)))))
  have flagT := (checkedT.kept 0 (by decide)).trans
    (cmpT.norm.trans (candT.norm.trans (deltaT.norm.trans (mulT.norm.trans (sumT.norm.trans right.success)))))
  have budget : (((((a ++ h) ++ choice) ++ p) ++ k) ++ check).length ≤ 233000 := by
    simp only [List.length_append]
    omega
  exact ⟨_, _, _, budget, ((((pathS.append halfS).append choiceS).append powS).append squareS).append compareS,
    ((((pathT.append halfT).append choiceT).append powT).append squareT).append compareT,
    ⟨checkedS.next, (real_one c checkedS).trans ((work_saved c cmpS (other := 2) (by decide)).trans actualS),
      orientation c checkedS squareValS deltaValueS, flagS⟩,
    ⟨checkedT.next, (real_one d checkedT).trans ((work_saved d cmpT (other := 2) (by decide)).trans actualT),
      orientation d checkedT squareValT deltaValueT, flagT⟩⟩

end Crypto.BlsFp2Sqrt.ARM64
