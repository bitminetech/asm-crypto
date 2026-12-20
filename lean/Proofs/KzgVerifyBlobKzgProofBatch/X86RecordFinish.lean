import Proofs.KzgVerifyBlobKzgProofBatch.X86RecordPlan

set_option autoImplicit false
set_option maxRecDepth 64000
set_option maxHeartbeats 18000000
namespace Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.Records
open Crypto.Baseline (Address Region Authority BorrowScope)
open Initialize (frame)
open Validation (Tables)
open X86
open Crypto.X86_64 (byteView byteView_read64 byteView_write64)

variable {ctx : Context} {l : Caller.Layout} {v : Input} {entry s t u f z : Cpu}
    {i time : Nat} {y : Bool} {xs es : Events} {b : BlobRow} {r : PointRow}
open Crypto.KzgVerifyBlobKzgProofBatch.Image
open Crypto.Kzg.VerifyBlobKzgProofBatch.Dispatch
variable {row : RowLog} {trace : Trace} {base : Cpu}
open Crypto.X86_64 (DataByte)
open Crypto.Kzg.CellChallenge.X86_64 (Ready)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.HMACSHA256.X86_64 (PermittedAccesses)

theorem Run.cursor (h : Run ctx (l.buffers v) v i time s trace f)
    (d : Cycle ctx l v entry i s)
    (space : Caller.Space l v (frame entry)) (held : Caller.Borrow ctx.parent l v (frame entry)) :
    Cursor.cursor f = (Transcript.digest (l.scratch v) v.blobs.size).base ∧ f.ms = none := by
  induction h with
  | @stop i time s eq g =>
    subst i
    rw [tested,Loops.branch _ _ g.live g.canonicalPC]
    exact ⟨d.ptr.trans (Transcript.cursor_done _ _),g.live⟩
  | more turn _ ih => exact ih (d.step turn space held)

structure Written (ctx : Context) (l : Caller.Layout) (v : Input) (entry s : Cpu) : Prop
    extends Current l v entry s where
  pc : s.rip = ctx.base + BitVec.ofNat 64 (RandomArgs.offset false)
  cursor : Cursor.cursor s = (Transcript.digest (l.scratch v) v.blobs.size).base
  buffer : Header.buffer s = (Transcript.work (l.scratch v) v.blobs.size).base
  live : s.ms = none

theorem written {a : Batch} (d : Current l v entry s) (h : Header.Start ctx.profile ctx.base ctx.adx ctx.auth s (l.scratch v) v.blobs.size)
    (space : Caller.Space l v (frame entry)) (held : Caller.Borrow ctx.parent l v (frame entry))
    (valid : (l.buffers v).Valid v)
    (finished : Header.Complete ctx (l.buffers v) v a time s xs trace u) :
    Written ctx l v entry u := by
  have after := d.advance (headerFrame d h space held valid finished) space held
  have last := finished.records.run.cursor (d.begin h space held valid) space held
  refine ⟨after,finished.records.pc,last.1,?_,last.2⟩
  have eq : Crypto.Kzg.BatchImages.Workspace.blobData v.blobs.size =
      532480 + 560 * v.blobs.size := by
    unfold Crypto.Kzg.BatchImages.Workspace.blobData
    omega
  unfold Transcript.work
  rw [eq]
  exact after.tables.columns.message

#print axioms Run.cursor
#print axioms written
end Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.Records
