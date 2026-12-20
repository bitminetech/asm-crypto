import Proofs.KzgVerifyBlobKzgProofBatch.X86ValidationJourney

set_option autoImplicit false
set_option maxRecDepth 46000
set_option maxHeartbeats 4500000
namespace Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.Validation
open Crypto.Baseline (Region Address Authority)
open Crypto.Kzg.VerifyBlobKzgProofBatch.Dispatch (Placement)
open X86
open Loops (Guard test back testState backState Back)
open Calculate (RowTrace Body)
open Reject (Gate Exit next out)

open Initialize (frame first Launch Setup)
attribute [local irreducible] first
variable {ctx : Context} {v : Input} {w : Buffers} {i : Nat} {s u t : Cpu}
    {row : RowTrace} {check : Check} {a : Batch} {trace : Trace} {k : Option Check}
variable {l : Caller.Layout} {entry : Cpu} {env : Records.Context}

open Initialize (Columns Positions)
open Crypto.BlsMillerLoop (Unchanged)
open Crypto.HMACSHA256 (regionSlice regionSlice_inside regionSlice_valid)
open Crypto.X86_64 (byteView byteView_read64 byteView_write64)

variable {parent : Crypto.Baseline.BorrowScope}
open Initialize (Route Early)
open Initial (records)
open Crypto.Kzg.G1Lincomb.X86_64 (Rom)
variable {rom : Rom} {time : Nat} {e : Records.Events} {z : Cpu}

open Transcript (Constants work)
open Crypto.KzgVerifyBlobKzgProofBatch.Image

theorem Run.stopped (run : Run ctx v w i s trace u k) (ok : k = none) :
    Installed ctx u ∧ u.ms = none := by
  induction run with
  | stop done guard =>
    rw [testState,Loops.branch _ _ guard.live guard.canonicalPC]
    exact ⟨⟨guard.profile,guard.code,guard.entry⟩,guard.live⟩
  | fail => cases ok
  | more _ _ _ _ _ _ _ ih => exact ih ok

structure HeaderAccess (ctx : Context) (l : Caller.Layout) (v : Input) (u : Cpu) : Prop where
  constants : Constants (Crypto.X86_64.byteView u.mem) (l.scratch v) (u.rip + 11490#64)
  grants : Crypto.Kzg.CellChallenge.X86_64.Ready ctx.auth u Header.ops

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
    u.regs.get .rsp = (frame entry).body := by
  rw [d.stack,ptr]
  change (frame entry).body - 8#64 + 8#64 = _
  rw [BitVec.sub_add_cancel]

theorem ToRows.localSlot (d : ToRows parent ctx l v entry e trace u) (ptr : ctx.stack = (frame entry).child)
    (h : Setup env l v entry) (off : Nat) (fits : off + 8 ≤ 104) :
    (⟨u.regs.get .rsp + BitVec.ofNat 64 off,8⟩ : Region).Valid ∧
    (⟨u.regs.get .rsp + BitVec.ofNat 64 off,8⟩ : Region).Disjoint (l.scratch v) := by
  have b := Initialize.split h.space.room
  rw [d.body ptr]
  have sub := regionSlice_inside _ off 8 b.localValid fits
  exact ⟨regionSlice_valid _ off 8 b.localValid fits,
    fun q hit => h.space.scratch q ⟨b.localIn q (sub q hit.1),hit.2⟩⟩

theorem ToRows.start (d : ToRows parent ctx l v entry e trace u) (ptr : ctx.stack = (frame entry).child)
    (h : Setup env l v entry) (g : HeaderAccess ctx l v u) :
    Header.Start ctx.profile ctx.base ctx.adx ctx.auth u (l.scratch v) v.blobs.size := by
  obtain ⟨img,live⟩ := d.run.stopped rfl
  have lo := d.localSlot ptr h 80 (by decide)
  have hi := d.localSlot ptr h 88 (by decide)
  refine ⟨⟨d.work,d.table.positions.count,g.constants,live,?_,?_⟩,img.profile,d.pc,
    img.code,img.entry,g.grants⟩
  · intro j hj
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hj
    rcases hj with rfl|rfl
    · exact lo.1
    · exact hi.1
  · intro j hj
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hj
    rcases hj with rfl|rfl
    · exact lo.2
    · exact hi.2

#print axioms Run.stopped
#print axioms ToRows.work
#print axioms ToRows.body
#print axioms ToRows.localSlot
#print axioms ToRows.start
end Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.Validation
