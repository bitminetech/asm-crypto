import Proofs.KzgVerifyBlobKzgProofBatch.X86WeightEnter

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

structure ExitAccess (ctx : Context) (p : Bool) (s : Cpu) : Prop extends Records.Installed ctx s where
  counter : Loops.Counter ctx.auth s
  target : canonical (s.rip + (x86Site (loop p)).backDelta) = true

theorem returning (d : Records.Current l v caller s) (space : Caller.Space l v (frame caller))
    (valid : (l.buffers v).Valid v) (pos : s.rip = link ctx p)
    (row : (Loops.index s).toNat = i) (alive : s.ms = none) (a : ExitAccess ctx p s) :
    Exit ctx (l.scratch v) v.blobs.size i p s := by
  have count := d.count space valid
  have slot := d.slot space 80 (by decide)
  refine ⟨⟨a.profile,?_,row,count,a.code,a.entry,a.counter,alive,a.target⟩,slot.1,slot.2⟩
  cases p <;> exact pos

theorem Position.exit (d : Position ctx l v caller p i s) (g : Loops.Guard (loop p) ctx.profile ctx.base i v.blobs.size ctx.adx ctx.auth s)
    (space : Caller.Space l v (frame caller)) (held : Caller.Borrow ctx.parent l v (frame caller))
    (valid : (l.buffers v).Valid v) (lt : i < v.blobs.size) (h : Site ctx (l.scratch v) v.blobs.size i p (tested p s))
    (a : ExitAccess ctx p (Multiply.out h.call.cpu)) :
    Exit ctx (l.scratch v) v.blobs.size i p (Multiply.out h.call.cpu) := by
  have m : Movement ctx l v caller s (tested p s) := testMovement g
  have now := d.toCurrent.advance m space held
  have b := h.movement now space held valid lt
  have back := Crypto.Kzg.BatchInverse.X86_64.Multiply.returned h.call
  refine returning (now.advance b space held) space valid (back.pc.trans h.enter.2.1) ?_ back.live a
  have same := now.localWord space b.stable ((h.effect now space valid lt).locals space) 80 (by decide)
  have eq : Loops.index (Multiply.out h.call.cpu) = Loops.index (tested p s) := by
    exact same
  exact (congrArg BitVec.toNat (eq.trans g.state.2.2.2.2)).trans d.index

#print axioms returning
#print axioms Position.exit
end Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.WeightStage
