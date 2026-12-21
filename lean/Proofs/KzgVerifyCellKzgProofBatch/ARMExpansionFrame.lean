import Proofs.KzgVerifyCellKzgProofBatch.DomainFrame
import Proofs.KzgVerifyCellKzgProofBatch.ARMExpansionTable

set_option autoImplicit false
set_option maxRecDepth 44000
set_option maxHeartbeats 5000000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.ARM64.Entrance.Expansion
open Crypto.Baseline (Address)
open Crypto.Kzg.BatchImages (CellRoutine)
open Crypto.Kzg.BatchImages.CellRoutine.ARM64
open Blocks (Context Installed Path)
open Arm64 Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64 (decodedEvents)

open Crypto.BlsMillerLoop (Stack)
open Crypto.HMACSHA256 (stackRegion)
open Clear (Bank)
variable {c : Context} {s t z u : State} {xs log ys events : Log}
  {j : First c s} {k : Second c t} {l : Layout} {v : Input} {p : Table.Prefix}

attribute [local irreducible] args launch

theorem Natural.frame (h : Natural j xs log t) (b : Bank l v p u s) :
    Shifts.Frame l (stack u) s.mem t.mem := by
  have ptr : (launch c .roots s).readReg64 .x1 = l.work + 8 :=
    Eq.trans (show (launch c .roots s).readReg64 .x1 = s.readReg64 .x24 from j.ready.fields.2.2.1) b.work
  have data : Crypto.Kzg.RootsOfUnity.Qualified.ARM64.tableArea (launch c .roots s) 8192 = Shifts.domain l := by
    unfold Crypto.Kzg.RootsOfUnity.Qualified.ARM64.tableArea
    rw [ptr]; rfl
  have frame : Crypto.Kzg.RootsOfUnity.Qualified.ARM64.frameArea (launch c .roots s) =
      stackRegion (stack u).child 368 := by
    change stackRegion ((launch c .roots s).sp) _ = _
    rw [j.ready.fields.1,b.sp]
    simp [Stack.child,Entrance.stack]
  constructor
  intro q free _link miss
  have same := h.body.frame q (frame.symm ▸ free 368 (by change _ ≤ 3856; decide)) (data.symm ▸ miss)
  rw [j.ready.stable] at same
  exact same

theorem Natural.bank (h : Natural j xs log t) (b : Bank l v p u s) :
    Bank l v p u t := by
  apply b.move h.back.2
  intro off small
  exact b.room.localWord ((h.frame b).localFrame b.room) off (by omega)

theorem Reversal.frame (r : Reversal k ys events z) (b : Bank l v p u t) :
    Shifts.Frame l (stack u) t.mem z.mem := by
  have data : Crypto.KzgBitReversal.arena (k.call.cpu.readReg64 .x0) 13 32 = Shifts.domain l := by
    rw [k.dest,b.work]; rfl
  constructor
  intro q _free _link miss
  have same := r.body.frame q (data.symm ▸ miss)
  rw [k.machine,k.ready.stable] at same
  exact same

theorem Reversal.bank (r : Reversal k ys events z) (b : Bank l v p u t) :
    Bank l v p u z := by
  apply b.move r.back.2
  intro off small
  exact b.room.localWord ((r.frame b).localFrame b.room) off (by omega)

#print axioms Natural.frame
#print axioms Natural.bank
#print axioms Reversal.frame
#print axioms Reversal.bank
end Crypto.Kzg.VerifyCellKzgProofBatch.ARM64.Entrance.Expansion
