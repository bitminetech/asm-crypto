import Proofs.KzgRecoverCellsAndKzgProofs.X86TransformPass
import Proofs.KzgRecoverCellsAndKzgProofs.ArenaFrame

set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 6000000
namespace Crypto.Kzg.RecoverCellsAndKzgProofs.X86_64.Entrance.Transform
open Crypto.Baseline (Address)
open X86
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.HMACSHA256.X86_64 (rangeEvents)

open Blocks (Context Path Installed)
open Crypto.BlsMillerLoop (Stack Unchanged)
open Crypto.HMACSHA256 (stackRegion)
open EthLib.Cryptography.Kzg (CosetEvals)
open Arena (Impact area)
open Rows (Held Slots Validated)
open Crypto.X86_64 (byteView)

variable {c : Context} {l : Layout} {v : Input} {s t u w z : Cpu} {p : Phase}
  {ys : List CosetEvals} {xs log : Log} {j : First p c s} {k : Second c s}

attribute [local irreducible] args launch

def Phase.area : Phase → Arena.Area
  | .full => .roots
  | .small => .reduced

theorem Ready.link {b : Step} (r : Ready c b s) (bank : Held l v u s)
    (q : Address) (away : ¬(stack u).returnSlot.Contains q) :
    (byteView (launch c b s).mem).cells q = (byteView s.mem).cells q := by
  have valid : (stack u).returnSlot.Valid := by
    rw [← Stack.slice_link]
    exact Crypto.HMACSHA256.regionSlice_valid _ _ _ (Stack.valid bank.table.room.space.room)
      (by change 2352 + 8 ≤ 2448; decide)
  rw [r.pushed,Crypto.X86_64.byteView_write64,bank.bindings.sp]
  exact Crypto.BlsPairingCheck.outside_store _ _ valid q away

theorem Natural.table (h : Natural j xs log t) (b : Held l v u s) :
    RootsOfUnity.Prefix (byteView t.mem) (area l v p.area).base p.size p.size := by
  have a := h.prefix
  rw [b.bindings.work] at a
  rw [Arena.base]
  cases p <;> exact a

theorem Natural.frame (h : Natural j xs log t) (b : Held l v u s) :
    Impact l v (stack u) p.area (byteView s.mem) (byteView t.mem) := by
  have ptr : (launch c p.step s).regs.get .rsi = s.regs.get .r13 + p.delta := by
    cases p <;> exact j.ready.fields.2.2.1
  have data : Crypto.Kzg.RootsOfUnity.Qualified.X86_64.tableArea (launch c p.step s) p.size = area l v p.area := by
    unfold Crypto.Kzg.RootsOfUnity.Qualified.X86_64.tableArea
    rw [ptr,b.bindings.work]
    cases p <;> simp [Phase.delta,Phase.size,Phase.area,RootsOfUnity.outputRegion,
      Arena.area,Arena.offset,Arena.bytes,BatchImages.Workspace.slot,Crypto.HMACSHA256.regionSlice,
      Layout.scratch,BitVec.add_assoc]
  have frame : Crypto.Kzg.RootsOfUnity.Qualified.X86_64.stackArea (launch c p.step s) =
      stackRegion (stack u).child 328 := by
    change stackRegion ((launch c p.step s).regs.get .rsp) _ = _
    rw [j.ready.fields.1,b.bindings.sp]
    rfl
  constructor
  intro q free link miss
  have same := h.body.frame q (frame.symm ▸ free 328 (by change _ ≤ 2352; decide)) (data.symm ▸ miss)
  exact same.trans (j.ready.link b q link)

theorem Reversal.frame (r : Reversal k xs log t) (b : Held l v u s)
    (ptr : s.regs.get .r13 + 262144#64 = (area l v .extended).base) :
    Impact l v (stack u) .extended (byteView s.mem) (byteView t.mem) := by
  have arg : (launch c .reverse s).regs.get .rdi = s.regs.get .r13 + 262144#64 := k.ready.fields.2.1
  have data : Crypto.KzgBitReversal.arena (k.call.cpu.regs.get .rdi) 13 32 = area l v .extended := by
    rw [k.machine,arg,ptr]
    rfl
  have frame : Crypto.KzgBitReversal.X86_64.scratchRegion k.call.cpu =
      stackRegion (stack u).child 56 := by
    rw [k.machine]
    change stackRegion ((launch c .reverse s).regs.get .rsp) 56 = _
    rw [k.ready.fields.1,b.bindings.sp]
    rfl
  constructor
  intro q free link miss
  have same := r.body.frame q (data.symm ▸ miss) (frame.symm ▸ free 56 (by change _ ≤ 2352; decide))
  rw [k.machine] at same
  exact same.trans (k.ready.link b q link)

#print axioms Ready.link
#print axioms Natural.table
#print axioms Natural.frame
#print axioms Reversal.frame
end Crypto.Kzg.RecoverCellsAndKzgProofs.X86_64.Entrance.Transform
