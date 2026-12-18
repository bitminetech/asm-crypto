import Proofs.BlsMillerAdd.ARMJump

set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 1100000
namespace Crypto.BlsMillerAdd.ARM64

open Crypto.Poly1305 (Word)
open Arm64 (State)
open Crypto.BlsMiller (Inputs Layout PlanExecution Fixed owned)
open Crypto.BlsMiller.ARM64 (sumAnchor aligned_offset)
open Crypto.BlsG2Double (pointRegion readPoint)
open Crypto.BlsFp6Neg (readFp2)
open Crypto.BlsFp6Mul (reduced)
open Crypto.BlsG2Add (source inputValue)
open Crypto.BlsG2Add.ARM64 (layout stackRegion)


variable {base : Word} {child : State} {l : Layout} {own : Nat}

theorem SumSite.input (a : SumSite base l own child) (side : Bool) :
    pointRegion (source (BlsG2Add.ARM64.layout child) side) = inputRegion l side := by
  cases side <;> simp [source,a.first,a.second,inputRegion]

theorem SumSite.dest (a : SumSite base l own child) :
    pointRegion (BlsG2Add.ARM64.layout child).destination = l.bank .state := by rw [a.dst]; rfl

theorem SumSite.aligned (a : SumSite base l own child) (side : Bool) :
    (source (BlsG2Add.ARM64.layout child) side).toNat % 8 = 0 := by
  cases side
  · change (BlsG2Add.ARM64.layout child).first.toNat % 8 = 0
    rw [a.first]
    exact a.ctx.bounds.aligned.slot .w3
  · change (BlsG2Add.ARM64.layout child).second.toNat % 8 = 0
    rw [a.second]
    exact a.ctx.bounds.aligned.bank .work

theorem SumSite.stack_owned (a : SumSite base l own child) (p : Word)
    (hit : (BlsG2Add.ARM64.stackRegion child).Contains p) : (l.stack own).Contains p :=
  a.ctx.bounds.space.toGeometry.spill_inside a.ctx.bounds.space.toExtents p (a.stack ▸ hit)

theorem SumSite.stack_fixed (a : SumSite base l own child) {r : Crypto.Baseline.Region}
    (fixed : Fixed l own r) : (BlsG2Add.ARM64.stackRegion child).Disjoint r :=
  fun p h => fixed p (.inr (.inr (a.stack_owned p h.1))) h.2

theorem SumSite.out_fixed (a : SumSite base l own child) {r : Crypto.Baseline.Region}
    (fixed : Fixed l own r) : (pointRegion (BlsG2Add.ARM64.layout child).destination).Disjoint r := by
  rw [a.dest]
  exact fun p h => fixed p (.inl h.1) h.2


theorem SumSite.sp_aligned (a : SumSite base l own child) : child.spAligned = true := by
  rw [Arm64.State.spAligned,a.sp]
  apply beq_iff_eq.mpr
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and]
  change l.work.toNat &&& (2^4 - 1) = 0
  rw [Nat.and_two_pow_sub_one_eq_mod]
  exact a.ctx.bounds.aligned.work

theorem SumSite.link_aligned (a : SumSite base l own child) :
    (child.readReg64 .lr).toNat % 4 = 0 := by
  rw [a.link]
  have h := aligned_offset base 376#64 a.ctx.bounds.alignedBase (by decide)
  omega

theorem SumSite.base_aligned (a : SumSite base l own child) :
    (sumAnchor base).toNat % 8 = 0 :=
  aligned_offset base (BitVec.ofInt 64 Image.arm64G2AddDelta) a.ctx.bounds.alignedBase (by decide +kernel)

theorem reduced_point (d : BlsG2Add.Layout) (m : Arm64.Memory) (side : Bool)
    (valid : BlsG2Neg.Valid (readPoint m (source d side))) :
    ∀ i, reduced (inputValue d m side i) := by
  simp only [BlsG2Neg.Valid,BlsG2Neg.ValidCoordinate,BlsFpNeg.Valid,readPoint,
    BlsFp2Add.Coefficients.bytes,BlsFpNeg.ofLE_words] at valid
  intro i
  fin_cases i
  · change reduced (readFp2 m (source d side + 0#64)).values
    rw [BitVec.add_zero]
    exact valid.1
  · exact valid.2.1
  · exact valid.2.2

theorem SumSite.canonical (a : SumSite base l own child) {m n : Arm64.Memory}
    (steps : PlanExecution l stages m n) (h : Inputs l m) (stage : Staged l n child.mem) :
    ∀ side i, reduced (inputValue (BlsG2Add.ARM64.layout child) child.mem side i) := by
  obtain ⟨left,right⟩ := stage.canonical steps a.ctx.bounds.space.valid a.ctx.bounds.kind h
  intro side
  apply reduced_point
  cases side
  · change BlsG2Neg.Valid (readPoint _ (BlsG2Add.ARM64.layout child).first)
    rw [a.first]
    exact left
  · change BlsG2Neg.Valid (readPoint _ (BlsG2Add.ARM64.layout child).second)
    rw [a.second]
    exact right

#print axioms SumSite.input
#print axioms SumSite.dest
#print axioms SumSite.aligned
#print axioms SumSite.stack_owned
#print axioms SumSite.stack_fixed
#print axioms SumSite.out_fixed
#print axioms SumSite.sp_aligned
#print axioms SumSite.link_aligned
#print axioms SumSite.base_aligned
#print axioms reduced_point
#print axioms SumSite.canonical

end Crypto.BlsMillerAdd.ARM64
