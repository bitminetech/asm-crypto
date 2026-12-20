import Proofs.KzgVerifyBlobKzgProofBatch.RISCVValidationJourney

set_option autoImplicit false
set_option maxRecDepth 46000
set_option maxHeartbeats 4500000
namespace Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Validation
open Crypto.Baseline (Region Address Authority)
open Crypto.Kzg.VerifyBlobKzgProofBatch.Dispatch (Placement)
open Crypto.RISCV64 (CPU)
open Loops (Guard test back testState backState Back)
open Calculate (RowTrace Body)
open Reject (Gate Exit next out)

open Initialize (frame first Launch Setup)
attribute [local irreducible] first
variable {ctx : Context} {v : Input} {w : Buffers} {i : Nat} {s u t : CPU}
    {row : RowTrace} {check : Check} {a : Batch} {trace : Trace} {k : Option Check}
variable {l : Caller.Layout} {entry : CPU} {env : Records.Context}

open Initialize (Columns Positions)
open Crypto.BlsMillerLoop (Unchanged)
open Crypto.HMACSHA256 (regionSlice regionSlice_inside regionSlice_valid)

variable {parent : Crypto.Baseline.BorrowScope}
open Initialize (Route Early)
open Initial (records)
open Crypto.Kzg.G1Lincomb.RISCV64 (Rom)
variable {rom : Rom} {time : Nat} {e : Records.Events} {z : CPU} {ticks : Nat → Nat}

open Transcript (Constants work)
open Crypto.KzgVerifyBlobKzgProofBatch.Image
open Crypto.AES128CTR.RISCV64 (DataGrants)
open Crypto.AES128CTR.RISCV64.Op (core)

theorem Run.stopped (run : Run ctx v w i s trace u k) (ok : k = none) :
    Installed ctx u := by
  induction run with
  | stop done guard =>
    rw [testState,Loops.branch]
    exact ⟨guard.profile,⟨guard.code.bytes,guard.code.readOnly⟩,
      ⟨guard.entry.align,guard.entry.executable⟩⟩
  | fail => cases ok
  | more _ _ _ _ _ ih => exact ih ok

structure HeaderAccess (ctx : Context) (l : Caller.Layout) (v : Input) (u : CPU) : Prop where
  constants : Constants u.mem (l.scratch v) (u.pc + 9172#64)
  grants : DataGrants (Header.ops.map core) u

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
    u.reg 2 = (frame entry).body := by
  rw [d.stack,ptr]
  simp [Crypto.BlsMillerLoop.Stack.child,frame]

theorem ToRows.localSlot (d : ToRows parent ctx l v entry e trace u) (ptr : ctx.stack = (frame entry).child)
    (h : Setup env l v entry) (off : Nat) (fits : off + 8 ≤ 48) :
    (⟨u.reg 2 + BitVec.ofNat 64 off,8⟩ : Region).Valid ∧
    (⟨u.reg 2 + BitVec.ofNat 64 off,8⟩ : Region).Disjoint (l.scratch v) := by
  have b := Initialize.split h.space.room
  rw [d.body ptr]
  have sub := regionSlice_inside _ off 8 b.localValid fits
  exact ⟨regionSlice_valid _ off 8 b.localValid fits,
    fun q hit => h.space.scratch q ⟨b.localIn q (sub q hit.1),hit.2⟩⟩

theorem ToRows.start (d : ToRows parent ctx l v entry e trace u) (ptr : ctx.stack = (frame entry).child)
    (h : Setup env l v entry) (g : HeaderAccess ctx l v u) :
    Header.Start ctx.profile ctx.base u (l.scratch v) v.blobs.size := by
  have img := d.run.stopped rfl
  have slot := d.localSlot ptr h 40 (by decide)
  exact ⟨⟨d.work,d.table.positions.count,g.constants,slot.1,slot.2⟩,img.profile,d.pc,
    img.code,img.entry,g.grants⟩

#print axioms Run.stopped
#print axioms ToRows.work
#print axioms ToRows.body
#print axioms ToRows.localSlot
#print axioms ToRows.start
end Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Validation
