import Proofs.KzgVerifyCellKzgProofBatch.DomainFrame
import Proofs.KzgVerifyCellKzgProofBatch.X86ExpansionTable

set_option autoImplicit false
set_option maxRecDepth 44000
set_option maxHeartbeats 5000000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Entrance.Expansion
open Crypto.Baseline (Address)
open Crypto.Kzg.BatchImages (CellRoutine)
open Crypto.Kzg.BatchImages.CellRoutine.X86_64
open Blocks (Context Installed)
open X86
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.X86_64 (byteView)

open Crypto.BlsMillerLoop (Stack)
open Crypto.HMACSHA256 (stackRegion)
open Clear (Bank)
variable {c : Context} {s t z u : Cpu} {xs log ys events : Log}
  {j : First c s} {k : Second c t} {l : Layout} {v : Input} {p : Table.Prefix}

attribute [local irreducible] args launch

theorem Ready.link {b : Step} (r : Ready c b s) (bank : Bank l v p u s)
    (q : Address) (away : ¬(stack u).returnSlot.Contains q) :
    (byteView (launch c b s).mem).cells q = (byteView s.mem).cells q := by
  have valid : (stack u).returnSlot.Valid := by
    rw [← Stack.slice_link]
    exact Crypto.HMACSHA256.regionSlice_valid _ _ _ (Stack.valid bank.room.space.room)
      (by change 3688 + 8 ≤ 3944; decide)
  rw [r.pushed,Crypto.X86_64.byteView_write64,bank.sp]
  exact Crypto.BlsPairingCheck.outside_store _ _ valid q away

theorem Natural.frame (h : Natural j xs log t) (b : Bank l v p u s) :
    Shifts.Frame l (stack u) (byteView s.mem) (byteView t.mem) := by
  have ptr : (launch c .roots s).regs.get .rsi = l.work + 8 :=
    Eq.trans (show (launch c .roots s).regs.get .rsi = s.regs.get .r15 from j.ready.fields.2.2.1) b.work
  have data : Crypto.Kzg.RootsOfUnity.Qualified.X86_64.tableArea (launch c .roots s) 8192 = Shifts.domain l := by
    unfold Crypto.Kzg.RootsOfUnity.Qualified.X86_64.tableArea
    rw [ptr]; rfl
  have frame : Crypto.Kzg.RootsOfUnity.Qualified.X86_64.stackArea (launch c .roots s) =
      stackRegion (stack u).child 328 := by
    change stackRegion ((launch c .roots s).regs.get .rsp) _ = _
    rw [j.ready.fields.1,b.sp]
    rfl
  constructor
  intro q free link miss
  have same := h.body.frame q (frame.symm ▸ free 328 (by change _ ≤ 3688; decide)) (data.symm ▸ miss)
  exact same.trans (j.ready.link b q link)

theorem Natural.bank (h : Natural j xs log t) (b : Bank l v p u s) :
    Bank l v p u t := by
  apply b.move h.back.2
  intro off small
  exact b.room.localWord ((h.frame b).localFrame b.room) off (by omega)

theorem Reversal.frame (r : Reversal k ys events z) (b : Bank l v p u t) :
    Shifts.Frame l (stack u) (byteView t.mem) (byteView z.mem) := by
  have data : Crypto.KzgBitReversal.arena (k.call.cpu.regs.get .rdi) 13 32 = Shifts.domain l := by
    rw [k.dest,b.work]; rfl
  have frame : Crypto.KzgBitReversal.X86_64.scratchRegion k.call.cpu =
      stackRegion (stack u).child 56 := by
    rw [k.machine]
    change stackRegion ((launch c .reverse t).regs.get .rsp) 56 = _
    rw [k.ready.fields.1,b.sp]
    rfl
  constructor
  intro q free link miss
  have same := r.body.frame q (data.symm ▸ miss) (frame.symm ▸ free 56 (by change _ ≤ 3688; decide))
  rw [k.machine] at same
  exact same.trans (k.ready.link b q link)

theorem Reversal.bank (r : Reversal k ys events z) (b : Bank l v p u t) :
    Bank l v p u z := by
  apply b.move r.back.2
  intro off small
  exact b.room.localWord ((r.frame b).localFrame b.room) off (by omega)

#print axioms Ready.link
#print axioms Natural.frame
#print axioms Natural.bank
#print axioms Reversal.frame
#print axioms Reversal.bank
end Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Entrance.Expansion
