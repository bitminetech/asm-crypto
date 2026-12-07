import Proofs.BlsFp2Sqrt.ARMRoot

namespace Crypto.BlsFp2Sqrt.ARM64

open Arm64 Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.BlsFpNeg (modulus)
open Crypto.BlsFp6Mul (fromFp toFp)
open Crypto.BlsG1Add.ARM64 (boolWord)
open EthLib.Cryptography.Bls (Fp)

private def twiceCandidate : CallSite := ⟨364, .addition, .work 1, .work 2, some (.work 2), false⟩
private def mulImag : CallSite := ⟨392, .multiply, .work 3, .input 1, some (.work 0), false⟩

def imaginaryCandidate (s : State) : Fp := inputFp s 1 * (realCandidate s + realCandidate s).inverse
def rootExists (s : State) : Bool := (sqrtNorm s * sqrtNorm s).beq (norm s)
def realFirst (s : State) : Bool := (realCandidate s * realCandidate s).beq (delta s)

structure Candidates {base : Address} (c : Invocation base) (s : State) : Prop where
  next : Cursor base c.cpu s 396
  real : workValue c.cpu s 2 = fromFp (realCandidate c.cpu)
  imag : workValue c.cpu s 3 = fromFp (imaginaryCandidate c.cpu)
  orient : s.readReg64 .x22 = boolWord (realFirst c.cpu)
  success : s.readReg64 .x21 = boolWord (rootExists c.cpu)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8500000 in
theorem imaginary_pair {base : Address} (c d : Invocation base) {s t : State}
    (left : RootComputed c s) (right : RootComputed d t) (layout : SameLayout c.cpu d.cpu) :
    ∃ s' t' events, events.length ≤ 232000 ∧ LinkedExecution (imageAt base) s events s' ∧ LinkedExecution (imageAt base) t events t' ∧
      Candidates c s' ∧ Candidates d t' := by
  obtain ⟨s₁, t₁, a, aCount, sumPathS, sumPathT, sumS, sumT⟩ := addition_stage_pair c d twiceCandidate
    (by decide +kernel) rfl 1 rfl (.inr rfl) left.next right.next layout
    (reduced_eq _ _ left.root) (reduced_eq _ _ left.root) (reduced_eq _ _ right.root) (reduced_eq _ _ right.root)
  have value_one (k : Invocation base) {u v : State} (root : workValue k.cpu u 2 = fromFp (realCandidate k.cpu))
      (update : Updated base k.cpu u v twiceCandidate.offset 1
        ((leftValue base k.cpu u twiceCandidate + rightValue base k.cpu u twiceCandidate) % modulus)) :
      workValue k.cpu v 1 = fromFp (realCandidate k.cpu + realCandidate k.cpu) := by
    have eq : workValue k.cpu v 1 = (workValue k.cpu u 2 + workValue k.cpu u 2) % modulus := update.valueStored
    rw [eq, root, add_value]
  have doubledS := value_one c left.root sumS
  have doubledT := value_one d right.root sumT
  obtain ⟨s₂, t₂, b, bCount, inverseS, inverseT, invS, invT⟩ := inverse_stage_pair c d sumS.atNext sumT.atNext layout
    (reduced_eq _ _ doubledS) (reduced_eq _ _ doubledT)
  have value_inverse (k : Invocation base) {u v : State}
      (doubled : workValue k.cpu u 1 = fromFp (realCandidate k.cpu + realCandidate k.cpu))
      (update : Updated base k.cpu u v inverted.offset 0 (fromFp (toFp (workValue k.cpu u 1)).inverse)) :
      workValue k.cpu v 0 = fromFp ((realCandidate k.cpu + realCandidate k.cpu).inverse) := by
    rw [show workValue k.cpu v 0 = fromFp (toFp (workValue k.cpu u 1)).inverse from update.valueStored,
      doubled, roundtrip]
  have denominatorS := value_inverse c doubledS invS
  have denominatorT := value_inverse d doubledT invT
  obtain ⟨s₃, t₃, m, mCount, mulS, mulT, prodS, prodT⟩ := product_stage_pair c d mulImag
    (by decide +kernel) rfl 3 rfl (.inr rfl) invS.atNext invT.atNext layout
    (reduced_eq _ _ denominatorS) (reduced_eq _ _ denominatorT)
  have component (k : Invocation base) {u v : State}
      (read : Context base k.cpu u)
      (inverse : workValue k.cpu u 0 = fromFp ((realCandidate k.cpu + realCandidate k.cpu).inverse))
      (update : Updated base k.cpu u v mulImag.offset 3
        (BlsFpMul.referenceValue (leftValue base k.cpu u mulImag) (rightValue base k.cpu u mulImag))) :
      workValue k.cpu v 3 = fromFp (imaginaryCandidate k.cpu) := by
    have eq : workValue k.cpu v 3 = BlsFpMul.referenceValue
        (BlsFp2Mul.fieldValue u.mem ((Pointer.input 1).address base k.cpu)) (workValue k.cpu u 0) :=
      update.valueStored
    rw [eq, operand_eq k read 1, inverse, mul_value]
    rfl
  have realS := (work_saved c prodS (other := 2) (by decide)).trans
    ((work_saved c invS (other := 2) (by decide)).trans ((work_saved c sumS (other := 2) (by decide)).trans left.root))
  have realT := (work_saved d prodT (other := 2) (by decide)).trans
    ((work_saved d invT (other := 2) (by decide)).trans ((work_saved d sumT (other := 2) (by decide)).trans right.root))
  have budget : ((a ++ b) ++ m).length ≤ 232000 := by
    simp only [List.length_append]
    omega
  exact ⟨s₃, t₃, _, budget, (sumPathS.append inverseS).append mulS, (sumPathT.append inverseT).append mulT,
    ⟨prodS.atNext, realS, component c invS.atNext.context denominatorS prodS,
      prodS.delta.trans (invS.delta.trans (sumS.delta.trans left.orient)),
      prodS.norm.trans (invS.norm.trans (sumS.norm.trans left.success))⟩,
    ⟨prodT.atNext, realT, component d invT.atNext.context denominatorT prodT,
      prodT.delta.trans (invT.delta.trans (sumT.delta.trans right.orient)),
      prodT.norm.trans (invT.norm.trans (sumT.norm.trans right.success))⟩⟩

end Crypto.BlsFp2Sqrt.ARM64
