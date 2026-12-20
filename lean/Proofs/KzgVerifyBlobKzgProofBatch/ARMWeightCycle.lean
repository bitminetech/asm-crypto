import Proofs.KzgVerifyBlobKzgProofBatch.ARMWeightFrame

set_option autoImplicit false
set_option maxRecDepth 64000
set_option maxHeartbeats 18000000
namespace Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.WeightStage
open Records (Context Events Movement)
open Crypto.Baseline (Address Region Authority BorrowScope)
open Initialize (frame)
open Validation (Tables)
open Arm64 (State)

variable {ctx : Context} {l : Caller.Layout} {v : Input} {caller s t u f z : State}
    {i time : Nat} {y : Bool} {xs es : Events} {b : BlobRow} {r : PointRow}

open Weights (cell array Literal usable)
open Crypto.KzgVerifyBlobKzgProofBatch.Image
variable {a : Batch} {e : Events} {log : Initial.Trace}
open Crypto.Kzg.VerifyBlobKzgProofBatch.Dispatch
variable {p : Bool} {trace : Trace} {body : Multiply.Log}

structure GuardAccess (ctx : Context) (_p : Bool) (s : State) : Prop extends Records.Installed ctx s

theorem Position.guard (d : Position ctx l v caller p i s)
    (space : Caller.Space l v (frame caller)) (valid : (l.buffers v).Valid v) (a : GuardAccess ctx p s) :
    Loops.Guard (loop p) ctx.profile ctx.base i v.blobs.size s :=
  ⟨a.profile,d.pc,d.index,d.toCurrent.count space valid,a.code,d.live⟩

theorem Position.pointer (d : Position ctx l v caller p i s)
    (_g : Loops.Guard (loop p) ctx.profile ctx.base i v.blobs.size s) (eq : p = false) :
    (tested p s).readReg64 .x27 = (array (l.scratch v) v.blobs.size false).base := by
  subst p
  rw [tested,Loops.branch]
  exact d.powers rfl

theorem Exit.pointer (_h : Exit ctx (l.scratch v) v.blobs.size i p s) (eq : p = false) :
    (next p s).readReg64 .x27 = s.readReg64 .x27 := by
  subst p
  rw [next,Loops.advance]
  rfl

theorem Exit.live (h : Exit ctx (l.scratch v) v.blobs.size i p s) :
    (next p s).status = .Running := by
  rw [next,Loops.advance]
  exact h.jump.live

#print axioms Exit.live

theorem Position.step (d : Position ctx l v caller p i s)
    (turn : Turn ctx v (l.scratch v) p i s body u)
    (space : Caller.Space l v (frame caller)) (held : Caller.Borrow ctx.parent l v (frame caller))
    (valid : (l.buffers v).Valid v) : Position ctx l v caller p (i+1) (next p u) := by
  have updated := d.toCurrent.advance (turn.movement d.toCurrent space held valid) space held
  cases turn with
  | mk lt guard site walk exit =>
    have back := exit.jump.state lt
    refine ⟨updated,back.1,back.2.2.2,fun _ => Nat.succ_pos _,?_,?_⟩
    · intro eq
      exact (exit.pointer eq).trans (site.registers.2.trans (d.pointer guard eq))
    · exact exit.live

theorem Reached.position {start : Nat}
    (past : Reached ctx v (l.scratch v) p start t i s)
    (first : Position ctx l v caller p start t)
    (space : Caller.Space l v (frame caller)) (held : Caller.Borrow ctx.parent l v (frame caller))
    (valid : (l.buffers v).Valid v) : Position ctx l v caller p i s := by
  induction past with
  | first => exact first
  | step _ turn ih => exact ih.step turn space held valid

#print axioms Position.guard
#print axioms Position.pointer
#print axioms Exit.pointer
#print axioms Position.step
#print axioms Reached.position
end Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.WeightStage
