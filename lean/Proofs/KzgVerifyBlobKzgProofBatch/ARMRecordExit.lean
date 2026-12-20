import Proofs.KzgVerifyBlobKzgProofBatch.ARMRecordSites

set_option autoImplicit false
set_option maxRecDepth 64000
set_option maxHeartbeats 18000000
namespace Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Records
open Crypto.Baseline (Address Region Authority BorrowScope)
open Initialize (frame)
open Validation (Tables)
open Arm64 (State)

variable {ctx : Context} {l : Caller.Layout} {v : Input} {entry s t u f z : State}
    {i time : Nat} {y : Bool} {xs es : Events} {b : BlobRow} {r : PointRow}
open Crypto.KzgVerifyBlobKzgProofBatch.Image
open Crypto.Kzg.VerifyBlobKzgProofBatch.Dispatch
variable {row : RowLog} {trace : Trace} {base : State}
open Crypto.ARM64.Imported (BorrowEnvironment)

structure ExitAccess (ctx : Context) (s : State) : Prop extends Installed ctx s

theorem Transfer.exit (h : Transfer ctx (((l.buffers v).layout v i).row.point (l.buffers v).proofs true) s xs t)
    (d : Current l v entry s) (valid : (l.buffers v).Valid v) (lt : i < v.blobs.size)
    (space : Caller.Space l v (frame entry)) (held : Caller.Borrow ctx.parent l v (frame entry))
    (a : ExitAccess ctx t) : Cursor.Exit ctx.profile ctx.base (l.scratch v) v.blobs.size i t := by
  have m := h.movement space held rfl
  have endState := d.advance m space held
  have count := endState.count space valid
  have small : i < 2^64 := lt.trans (count ▸ (t.readReg64 .x25).isLt)
  have pos := h.result.2.2
  have index : t.readReg64 .x26 = BitVec.ofNat 64 i := h.loop.1.trans h.entry.idx
  have pc : (Cursor.updated t).pc = t.pc + 4#64 := by rfl
  refine ⟨a.profile,pos,a.code,h.live,h.loop.2.trans h.entry.cursor,
    ⟨a.profile,?_,?_,count,a.code,h.live⟩⟩
  · rw [pc,pos,BitVec.add_assoc];rfl
  · change (t.readReg64 .x26).toNat = i
    rw [index,BitVec.toNat_ofNat,Nat.mod_eq_of_lt small]

#print axioms Transfer.exit
end Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Records
