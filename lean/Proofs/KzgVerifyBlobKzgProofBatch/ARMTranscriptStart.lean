import Proofs.KzgVerifyBlobKzgProofBatch.ARMValidationJourney

set_option autoImplicit false
set_option maxRecDepth 46000
set_option maxHeartbeats 4500000
namespace Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Validation
open Crypto.Baseline (Region Address Authority)
open Crypto.Kzg.VerifyBlobKzgProofBatch.Dispatch (Placement)
open Arm64 (State)
open Loops (Guard test back testState backState Back)
open Calculate (RowTrace Body)
open Reject (Gate Exit next out)

open Initialize (frame first Launch Setup)
attribute [local irreducible] first
variable {ctx : Context} {v : Input} {w : Buffers} {i : Nat} {s u t : State}
    {row : RowTrace} {check : Check} {a : Batch} {trace : Trace} {k : Option Check}
variable {l : Caller.Layout} {entry : State} {env : Records.Context}

open Initialize (Columns Positions)
open Crypto.BlsMillerLoop (Unchanged)
open Crypto.HMACSHA256 (regionSlice regionSlice_inside regionSlice_valid)

variable {parent : Crypto.Baseline.BorrowScope}
open Initialize (Route Early)
open Initial (records)
open Crypto.Kzg.G1Lincomb.ARM64 (Rom)
variable {rom : Rom} {time : Nat} {e : Records.Events} {z : State}

open Transcript (Constants work)
open Crypto.KzgVerifyBlobKzgProofBatch.Image

theorem Run.stopped (run : Run ctx v w i s trace u k) (ok : k = none) :
    Installed ctx u ∧ u.status = .Running := by
  induction run with
  | stop done guard =>
    rw [testState,Loops.branch]
    exact ⟨⟨guard.profile,guard.code⟩,guard.live⟩
  | fail => cases ok
  | more _ _ _ _ _ ih => exact ih ok

structure HeaderAccess (ctx : Context) (l : Caller.Layout) (v : Input) (u : State) : Prop where
  constants : Constants u.mem (l.scratch v) (u.pc + 11428#64)
  access : Header.Access u
  readLo : u.mem.canRead (u.pc + 11428#64) 8 = true
  readHi : u.mem.canRead (u.pc + 11436#64) 8 = true
  store : ∀ j : Fin 4, u.mem.canWrite ((work (l.scratch v) v.blobs.size).base +
    BitVec.ofNat 64 (24+8*j.val)) 8 = true

theorem ToRows.work (d : ToRows parent ctx l v entry e trace u) :
    Header.buffer u = (work (l.scratch v) v.blobs.size).base := by
  have eq : Crypto.Kzg.BatchImages.Workspace.blobData v.blobs.size =
      532480 + 560 * v.blobs.size := by
    unfold Crypto.Kzg.BatchImages.Workspace.blobData
    omega
  unfold Transcript.work
  rw [eq]
  exact d.table.columns.message

theorem ToRows.body (d : ToRows parent ctx l v entry e trace u) (ptr : ctx.stack = (frame entry).child) :
    u.sp = (frame entry).body := by
  rw [d.stack,ptr]
  simp [Crypto.BlsMillerLoop.Stack.child,frame]

theorem ToRows.localSlot (d : ToRows parent ctx l v entry e trace u) (ptr : ctx.stack = (frame entry).child)
    (h : Setup env l v entry) (off : Nat) (fits : off + 8 ≤ 80) :
    (⟨u.sp + BitVec.ofNat 64 off,8⟩ : Region).Valid ∧
    (⟨u.sp + BitVec.ofNat 64 off,8⟩ : Region).Disjoint (l.scratch v) := by
  have b := Initialize.split h.space.room
  rw [d.body ptr]
  have sub := regionSlice_inside _ off 8 b.localValid fits
  exact ⟨regionSlice_valid _ off 8 b.localValid fits,
    fun q hit => h.space.scratch q ⟨b.localIn q (sub q hit.1),hit.2⟩⟩

theorem ToRows.start (d : ToRows parent ctx l v entry e trace u) (g : HeaderAccess ctx l v u) :
    Header.Start ctx.profile ctx.base u (l.scratch v) v.blobs.size := by
  obtain ⟨img,live⟩ := d.run.stopped rfl
  exact ⟨⟨d.work,d.table.positions.count,g.constants,g.access,g.readLo,g.readHi,g.store⟩,
    img.profile,d.pc,live,img.code⟩

#print axioms Run.stopped
#print axioms ToRows.work
#print axioms ToRows.body
#print axioms ToRows.localSlot
#print axioms ToRows.start
end Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Validation
