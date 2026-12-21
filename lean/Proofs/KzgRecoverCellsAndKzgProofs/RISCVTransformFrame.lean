import Proofs.KzgRecoverCellsAndKzgProofs.RISCVTransformPass
import Proofs.KzgRecoverCellsAndKzgProofs.ArenaFrame

set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 6000000
namespace Crypto.Kzg.RecoverCellsAndKzgProofs.RISCV64.Entrance.Transform
open Crypto.Baseline (Address)
open Crypto.RISCV64 (CPU)
open Crypto.Poly1305.RISCV64 (execute observations)

open Blocks (Context Path Installed)
open Crypto.BlsMillerLoop (Stack Unchanged)
open Crypto.HMACSHA256 (stackRegion)
open EthLib.Cryptography.Kzg (CosetEvals)
open Arena (Impact area)
open Rows (Held Slots Validated)

variable {c : Context} {l : Layout} {v : Input} {s t u w z : CPU} {p : Phase}
  {ys : List CosetEvals} {xs log : Log} {j : First p c s} {k : Second c s}

attribute [local irreducible] args launch

def Phase.area : Phase → Arena.Area
  | .full => .roots
  | .small => .reduced

theorem Natural.table (h : Natural j xs log t) (b : Held l v u s) :
    RootsOfUnity.Prefix t.mem (area l v p.area).base p.size p.size := by
  have a := h.prefix
  rw [b.bindings.work] at a
  rw [Arena.base]
  cases p <;> exact a

theorem Natural.frame (h : Natural j xs log t) (b : Held l v u s) :
    Impact l v (stack u) p.area s.mem t.mem := by
  have ptr : (launch c p.step s).reg 11 = s.reg 20 + p.delta := by
    cases p <;> exact j.ready.fields.2.2.1
  have data : Crypto.Kzg.RootsOfUnity.Qualified.RISCV64.tableArea (launch c p.step s) p.size = area l v p.area := by
    unfold Crypto.Kzg.RootsOfUnity.Qualified.RISCV64.tableArea
    change RootsOfUnity.outputRegion ((launch c p.step s).reg 11) _ = _
    rw [ptr,b.bindings.work]
    cases p <;> simp [Phase.delta,Phase.size,Phase.area,RootsOfUnity.outputRegion,
      Arena.area,Arena.offset,Arena.bytes,BatchImages.Workspace.slot,Crypto.HMACSHA256.regionSlice,
      Layout.scratch,BitVec.add_assoc]
  have frame : Crypto.Kzg.RootsOfUnity.Qualified.RISCV64.stackArea (launch c p.step s) =
      stackRegion (stack u).child 480 := by
    change stackRegion ((launch c p.step s).reg 2) _ = _
    rw [j.ready.fields.1,b.bindings.sp]
    simp [Stack.child,Entrance.stack]
  constructor
  intro q free _link miss
  have same := h.body.frame q (frame.symm ▸ free 480 (by change _ ≤ 2592; decide)) (data.symm ▸ miss)
  rw [j.ready.stable] at same
  exact same

theorem Reversal.frame (r : Reversal k xs log t) (_b : Held l v u s)
    (ptr : s.reg 26 = (area l v .extended).base) :
    Impact l v (stack u) .extended s.mem t.mem := by
  have arg : (launch c .reverse s).reg 10 = s.reg 26 := k.ready.fields.2.1
  have data : Crypto.KzgBitReversal.arena (k.call.cpu.reg 10) 13 32 = area l v .extended := by
    rw [k.machine,arg,ptr]
    rfl
  constructor
  intro q _free _link miss
  have same := r.body.frame q (data.symm ▸ miss)
  rw [k.machine,k.ready.stable] at same
  exact same

#print axioms Natural.table
#print axioms Natural.frame
#print axioms Reversal.frame
end Crypto.Kzg.RecoverCellsAndKzgProofs.RISCV64.Entrance.Transform
