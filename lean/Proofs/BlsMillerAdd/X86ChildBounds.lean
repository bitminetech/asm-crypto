import Proofs.BlsMillerAdd.X86Jump

set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 1100000
namespace Crypto.BlsMillerAdd.X86_64

open Crypto.Poly1305 (Word)
open X86 Crypto.Baseline
open Crypto.X86_64 (byteView)
open Crypto.BlsG2Double.X86_64 (FeatureProfile)
open Crypto.BlsMiller (Inputs Layout PlanExecution Fixed owned below)
open Crypto.BlsMiller.X86_64 (sumAnchor)
open Crypto.BlsG2Double (pointRegion readPoint)
open Crypto.BlsFp6Neg (readFp2)
open Crypto.BlsFp6Mul (reduced)
open Crypto.BlsG2Add (source inputValue)
open Crypto.BlsG2Add.X86_64 (layout linkRegion)


variable [FeatureProfile] {start child : Cpu} {auth : Authority} {l : Layout} {own : Nat}

theorem SumSite.input (a : SumSite start auth l own child) (side : Bool) :
    pointRegion (source (BlsG2Add.X86_64.layout child) side) = inputRegion l side := by
  cases side <;> simp [source,a.first,a.second,inputRegion]

theorem SumSite.dest (a : SumSite start auth l own child) :
    pointRegion (BlsG2Add.X86_64.layout child).destination = l.bank .state := by rw [a.dst]; rfl

theorem SumSite.aligned (a : SumSite start auth l own child) (side : Bool) :
    (source (BlsG2Add.X86_64.layout child) side).toNat % 8 = 0 := by
  cases side
  · change (BlsG2Add.X86_64.layout child).first.toNat % 8 = 0
    rw [a.first]
    exact a.ctx.bounds.aligned.slot .w3
  · change (BlsG2Add.X86_64.layout child).second.toNat % 8 = 0
    rw [a.second]
    exact a.ctx.bounds.aligned.bank .work

theorem SumSite.stack (a : SumSite start auth l own child) :
    BlsG2Add.X86_64.stackRegion child = below l 1976 8 := by
  rw [BlsG2Add.X86_64.stackRegion,a.sp]
  rfl

theorem SumSite.return_slot (a : SumSite start auth l own child) :
    linkRegion child = below l 8 0 := by
  rw [linkRegion,a.sp]
  change _ = Region.mk (l.work - 0#64 - 8#64) 8
  rw [BitVec.sub_zero]

theorem SumSite.stack_owned (a : SumSite start auth l own child) (room : 1976 + 8 ≤ l.spill.bytes)
    (p : Word) (hit : (BlsG2Add.X86_64.stackRegion child).Contains p) : (l.stack own).Contains p :=
  a.ctx.bounds.space.below_stack room (by decide) p (a.stack ▸ hit)

theorem SumSite.stack_fixed (a : SumSite start auth l own child) (room : 1976 + 8 ≤ l.spill.bytes)
    {r : Region} (fixed : Fixed l own r) : (BlsG2Add.X86_64.stackRegion child).Disjoint r := by
  rw [a.stack]
  exact a.ctx.bounds.space.below_fixed room (by decide) fixed

theorem SumSite.out_fixed (a : SumSite start auth l own child) {r : Crypto.Baseline.Region}
    (fixed : Fixed l own r) : (pointRegion (BlsG2Add.X86_64.layout child).destination).Disjoint r := by
  rw [a.dest]
  exact fun p h => fixed p (.inl h.1) h.2


theorem SumSite.sp_aligned (a : SumSite start auth l own child) :
    (child.regs.get .rsp).toNat % 16 = 8 := by
  rw [a.sp,BitVec.toNat_sub,Nat.mod_mod_of_dvd _ (by decide : 16 ∣ 2^64),Nat.add_mod,
    a.ctx.bounds.aligned.work]
  decide

open Crypto.BlsG2Add.X86_64 (Image doubleAnchor)
theorem address_eq {x y : Cpu} (pc : x.rip = y.rip) (i : BlsG2Add.X86_64.Image) :
    i.addr x = i.addr y := by
  cases i with
  | wrapper => exact pc
  | child j =>
    cases j <;> simp only [BlsG2Add.X86_64.Image.addr,BlsG2Double.X86_64.Image.addr,BlsG2Double.X86_64.anchor,
      doubleAnchor,pc]

theorem SumSite.region (a : SumSite start auth l own child) (i : BlsG2Add.X86_64.Image) :
    BlsG2Add.X86_64.imageRegion child i =
      BlsMiller.X86_64.extent start (.sum (k := true) rfl i) := by
  unfold BlsG2Add.X86_64.imageRegion
  rw [address_eq a.pc]
  rfl

omit [FeatureProfile] in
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

theorem SumSite.canonical (a : SumSite start auth l own child) {m n : Arm64.Memory}
    (steps : PlanExecution l stages m n) (h : Inputs l m) (stage : Staged l n (byteView child.mem)) :
    ∀ side i, reduced (inputValue (BlsG2Add.X86_64.layout child) (byteView child.mem) side i) := by
  obtain ⟨left,right⟩ := stage.canonical steps a.ctx.bounds.space.valid a.ctx.bounds.kind h
  intro side
  apply reduced_point
  cases side
  · change BlsG2Neg.Valid (readPoint _ (BlsG2Add.X86_64.layout child).first)
    rw [a.first]
    exact left
  · change BlsG2Neg.Valid (readPoint _ (BlsG2Add.X86_64.layout child).second)
    rw [a.second]
    exact right

#print axioms SumSite.input
#print axioms SumSite.dest
#print axioms SumSite.aligned
#print axioms SumSite.stack
#print axioms SumSite.return_slot
#print axioms SumSite.stack_owned
#print axioms SumSite.stack_fixed
#print axioms SumSite.out_fixed
#print axioms SumSite.sp_aligned
#print axioms address_eq
#print axioms SumSite.region
#print axioms reduced_point
#print axioms SumSite.canonical

end Crypto.BlsMillerAdd.X86_64
