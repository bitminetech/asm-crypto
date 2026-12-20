import Proofs.KzgVerifyBlobKzgProofBatch.X86WeightFrame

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

structure GuardAccess (ctx : Context) (p : Bool) (s : Cpu) : Prop extends Records.Installed ctx s where
  counter : Loops.Counter ctx.auth s
  target : canonical (s.rip + (x86Site (loop p)).exitDelta) = true

theorem Position.guard (d : Position ctx l v caller p i s)
    (space : Caller.Space l v (frame caller)) (valid : (l.buffers v).Valid v) (a : GuardAccess ctx p s) :
    Loops.Guard (loop p) ctx.profile ctx.base i v.blobs.size ctx.adx ctx.auth s :=
  ⟨a.profile,d.pc,d.index,d.toCurrent.count space valid,a.code,a.entry,a.counter,d.live,a.target⟩

theorem Position.step (d : Position ctx l v caller p i s)
    (turn : Turn ctx v (l.scratch v) p i s body u)
    (space : Caller.Space l v (frame caller)) (held : Caller.Borrow ctx.parent l v (frame caller))
    (valid : (l.buffers v).Valid v) : Position ctx l v caller p (i+1) (next p u) := by
  have updated := d.toCurrent.advance (turn.movement d.toCurrent space held valid) space held
  cases turn with
  | mk lt guard site walk exit =>
    have back := exit.jump.state lt
    refine ⟨updated,back.1,back.2.2.2,fun _ => Nat.succ_pos _,?_⟩
    · rw [next,Loops.advance _ _ exit.jump.live exit.jump.canonicalPC,Loops.increased _ exit.jump.live]
      exact exit.jump.live

theorem Reached.position {start : Nat}
    (past : Reached ctx v (l.scratch v) p start t i s)
    (first : Position ctx l v caller p start t)
    (space : Caller.Space l v (frame caller)) (held : Caller.Borrow ctx.parent l v (frame caller))
    (valid : (l.buffers v).Valid v) : Position ctx l v caller p i s := by
  induction past with
  | first => exact first
  | step _ turn ih => exact ih.step turn space held valid

#print axioms Position.guard
#print axioms Position.step
#print axioms Reached.position
end Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.WeightStage
