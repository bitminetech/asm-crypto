import Proofs.KzgVerifyBlobKzgProofBatch.X86WeightCycle

set_option autoImplicit false
set_option maxRecDepth 64000
set_option maxHeartbeats 18000000
namespace Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.WeightStage
open Records (Context Events Movement)
open Crypto.Baseline (Address Region Authority BorrowScope)
open Initialize (frame)
open Validation (Tables)
open X86
open Crypto.X86_64 (byteView byteView_read64 byteView_write64)

variable {ctx : Context} {l : Caller.Layout} {v : Input} {caller s t u f z : Cpu}
    {i time : Nat} {y : Bool} {xs es : Events} {b : BlobRow} {r : PointRow}

open Weights (cell array Literal usable)
open Crypto.KzgVerifyBlobKzgProofBatch.Image
variable {a : Batch} {e : Events} {log : Initial.Trace}
open Crypto.Kzg.VerifyBlobKzgProofBatch.Dispatch
variable {p : Bool} {trace : Trace} {body : Multiply.Log}
open Crypto.Kzg.CellChallenge.X86_64 (Ready)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.HMACSHA256.X86_64 (PermittedAccesses)

structure StartAccess (ctx : Context) (p : Bool) (s : Cpu) : Prop extends Records.Installed ctx s where
  ready : Ready ctx.auth s (WeightArgs.ops p)
  can : canonical (target ctx p) = true
  push : PermittedAccesses ctx.auth (execute (WeightArgs.ops p) s)
    (Calls.call ctx.profile (WeightArgs.call p)) (Calls.callPush s)

theorem Position.start (d : Position ctx l v caller p i s) (g : Loops.Guard (loop p) ctx.profile ctx.base i v.blobs.size ctx.adx ctx.auth s)
    (space : Caller.Space l v (frame caller)) (held : Caller.Borrow ctx.parent l v (frame caller))
    (lt : i < v.blobs.size) (a : StartAccess ctx p (tested p s)) :
    WeightArgs.Start p (l.scratch v) v.blobs.size i ctx.profile ctx.base ctx.adx ctx.auth (tested p s) := by
  have m : Movement ctx l v caller s (tested p s) := testMovement g
  have c := d.toCurrent.advance m space held
  have pos := g.state.1
  rw [if_pos lt,BitVec.add_assoc] at pos
  have idx : Loops.index s = BitVec.ofNat 64 i := by rw [← d.index];simp
  refine ⟨d.positive,?_,?_,fun _ => c.tables.columns.zs,fun _ => c.tables.columns.products,
    fun _ => c.tables.positions.scratch,a.profile,?_,a.code,a.entry,?_,a.ready,a.can,a.push,?_,?_⟩
  · rw [tested,Loops.branch _ _ g.live g.canonicalPC]
    exact idx
  · exact c.tables.columns.powers
  · cases p <;> exact pos
  · rw [tested,Loops.branch _ _ g.live g.canonicalPC]
    exact d.live
  · rw [PointArgs.sp,c.stack]
    exact space.link
  · rw [PointArgs.sp,c.stack]
    exact space.linkScratch

#print axioms Position.start
end Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.WeightStage
