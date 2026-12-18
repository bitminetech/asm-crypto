import Proofs.BlsMillerAdd.RISCVStagePath
import Proofs.BlsG2Add.RISCVEqual

set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 950000
namespace Crypto.BlsMillerAdd.RISCV64

open Crypto.RISCV64 (CPU Addr)
open Crypto.BlsMiller (Inputs Layout PlanExecution Fixed owned)
open Crypto.BlsMiller.RISCV64 (sum_table sum_one sum_addr arithmeticPool extent oneRegion
  Image read_window write_window)
open Crypto.BlsG2Double (pointRegion readPoint)
open Crypto.BlsFp6Neg (readFp2)
open Crypto.BlsFp6Mul (reduced)
open Crypto.BlsG2Add (source inputValue)
open Crypto.BlsG2Add.RISCV64 (layout stackRegion)

variable {start child : CPU} {l : Layout} {own : Nat}

theorem SumSite.input (a : SumSite start l own child) (side : Bool) :
    pointRegion (source (BlsG2Add.RISCV64.layout child) side) = inputRegion l side := by
  cases side <;> simp [source,a.first,a.second,inputRegion]

theorem SumSite.dest (a : SumSite start l own child) :
    pointRegion (BlsG2Add.RISCV64.layout child).destination = l.bank .state := by rw [a.dst]; rfl

theorem SumSite.aligned (a : SumSite start l own child) (side : Bool) :
    (source (BlsG2Add.RISCV64.layout child) side).toNat % 8 = 0 := by
  cases side
  · change (BlsG2Add.RISCV64.layout child).first.toNat % 8 = 0
    rw [a.first]
    exact a.ctx.bounds.aligned.slot .w3
  · change (BlsG2Add.RISCV64.layout child).second.toNat % 8 = 0
    rw [a.second]
    exact a.ctx.bounds.aligned.bank .work

theorem SumSite.code (a : SumSite start l own child) (i : BlsG2Add.RISCV64.Image) :
    BlsG2Add.RISCV64.extent child i = extent start (Image.sum rfl i : Image true) := by
  unfold BlsG2Add.RISCV64.extent extent
  rw [sum_addr (k := true) rfl a.pc]
  rfl

theorem SumSite.stack_owned (a : SumSite start l own child) (p : Addr)
    (hit : (BlsG2Add.RISCV64.stackRegion child).Contains p) : (l.stack own).Contains p :=
  a.ctx.bounds.space.toGeometry.spill_inside a.ctx.bounds.space.toExtents p (a.stack ▸ hit)

theorem SumSite.stack_fixed (a : SumSite start l own child) {r : Crypto.Baseline.Region}
    (fixed : Fixed l own r) : (BlsG2Add.RISCV64.stackRegion child).Disjoint r :=
  fun p h => fixed p (.inr (.inr (a.stack_owned p h.1))) h.2

theorem SumSite.out_fixed (a : SumSite start l own child) {r : Crypto.Baseline.Region}
    (fixed : Fixed l own r) : (pointRegion (BlsG2Add.RISCV64.layout child).destination).Disjoint r := by
  rw [a.dest]
  exact fun p h => fixed p (.inl h.1) h.2

theorem SumSite.spill_aligned (a : SumSite start l own child) :
    (BlsG2Add.RISCV64.stackRegion child).base.toNat % 8 = 0 := by
  change (child.reg 2 - 2064#64).toNat % 8 = 0
  rw [a.sp, BitVec.toNat_sub,Nat.mod_mod_of_dvd _ (by decide : 8 ∣ 2^64)]
  rw [show (2064#64).toNat = 2064 from rfl]
  have align := a.ctx.bounds.aligned.work
  omega

theorem SumSite.link_aligned (a : SumSite start l own child) :
    (child.reg 1).toNat % 2 = 0 := by
  have even : start.pc.toNat % 2 = 0 := a.ctx.placed.even .wrapperCode
  rw [a.link,BitVec.toNat_add,Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 2^64),Nat.add_mod,even]
  decide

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

theorem SumSite.canonical (a : SumSite start l own child) {m n : Arm64.Memory}
    (steps : PlanExecution l stages m n) (h : Inputs l m) (stage : Staged l n child.mem) :
    ∀ side i, reduced (inputValue (BlsG2Add.RISCV64.layout child) child.mem side i) := by
  obtain ⟨left,right⟩ := stage.canonical steps a.ctx.bounds.space.valid a.ctx.bounds.kind h
  intro side
  apply reduced_point
  cases side
  · change BlsG2Neg.Valid (readPoint _ (BlsG2Add.RISCV64.layout child).first)
    rw [a.first]
    exact left
  · change BlsG2Neg.Valid (readPoint _ (BlsG2Add.RISCV64.layout child).second)
    rw [a.second]
    exact right

#print axioms SumSite.input
#print axioms SumSite.dest
#print axioms SumSite.aligned
#print axioms SumSite.code
#print axioms SumSite.stack_owned
#print axioms SumSite.stack_fixed
#print axioms SumSite.out_fixed
#print axioms SumSite.spill_aligned
#print axioms SumSite.link_aligned
#print axioms reduced_point
#print axioms SumSite.canonical

end Crypto.BlsMillerAdd.RISCV64
