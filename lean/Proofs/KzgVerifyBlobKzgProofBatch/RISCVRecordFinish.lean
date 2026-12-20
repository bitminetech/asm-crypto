import Proofs.KzgVerifyBlobKzgProofBatch.RISCVRecordPlan

set_option autoImplicit false
set_option maxRecDepth 64000
set_option maxHeartbeats 18000000
namespace Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Records
open Crypto.Baseline (Address Region Authority BorrowScope)
open Initialize (frame)
open Validation (Tables)
open Crypto.RISCV64 (CPU)

variable {ctx : Context} {l : Caller.Layout} {v : Input} {entry s t u f z : CPU}
    {i time : Nat} {y : Bool} {xs es : Events} {b : BlobRow} {r : PointRow}
open Crypto.KzgVerifyBlobKzgProofBatch.Image
open Crypto.Kzg.VerifyBlobKzgProofBatch.Dispatch
variable {row : RowLog} {trace : Trace} {base : CPU}
open Crypto.RISCV64 (Access MemorySchedule)
open Crypto.Poly1305.RISCV64 (CodeGrants)
open Crypto.AES128CTR.RISCV64 (DataGrants)
open Crypto.AES128CTR.RISCV64.Op (core)
open Crypto.RISCV64.SailPort
open Crypto.Kzg.FrToBytes.RISCV64 (Image)

theorem Run.cursor (h : Run ctx (l.buffers v) v i time s trace f)
    (d : Cycle ctx l v entry i s)
    (space : Caller.Space l v (frame entry)) (held : Caller.Borrow ctx.parent l v (frame entry)) :
    f.reg 24 = (Transcript.digest (l.scratch v) v.blobs.size).base := by
  induction h with
  | @stop i time s eq g =>
    subst i
    rw [tested,Loops.branch]
    have ptr := d.ptr.trans (Transcript.cursor_done _ _)
    simpa (config := {decide := true}) [CPU.reg,CPU.put] using ptr
  | more turn _ ih => exact ih (d.step turn space held)

structure Written (ctx : Context) (l : Caller.Layout) (v : Input) (entry s : CPU) : Prop
    extends Current l v entry s where
  pc : s.pc = ctx.base + BitVec.ofNat 64 (RandomArgs.offset false)
  cursor : s.reg 24 = (Transcript.digest (l.scratch v) v.blobs.size).base
  buffer : Header.buffer s = (Transcript.work (l.scratch v) v.blobs.size).base

theorem written {a : Batch} (d : Current l v entry s) (h : Header.Start ctx.profile ctx.base s (l.scratch v) v.blobs.size)
    (space : Caller.Space l v (frame entry)) (held : Caller.Borrow ctx.parent l v (frame entry))
    (valid : (l.buffers v).Valid v)
    (finished : Header.Complete ctx (l.buffers v) v a time s xs trace u) :
    Written ctx l v entry u := by
  have after := d.advance (headerFrame d h space held valid finished) space held
  have last := finished.records.run.cursor (d.begin h space held valid) space held
  refine ⟨after,finished.records.pc,last,?_⟩
  have eq : Crypto.Kzg.BatchImages.Workspace.blobData v.blobs.size =
      532480 + 560 * v.blobs.size := by
    unfold Crypto.Kzg.BatchImages.Workspace.blobData
    omega
  unfold Transcript.work
  rw [eq]
  exact after.tables.columns.message

#print axioms Run.cursor
#print axioms written
end Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Records
