import Proofs.KzgVerifyBlobKzgProofBatch.ARMWeightRegisters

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

theorem testMovement (_g : Loops.Guard (loop p) ctx.profile ctx.base i v.blobs.size s) :
    Movement ctx l v caller s (tested p s) := by
  rw [tested,Loops.branch]
  exact ⟨by constructor <;> rfl,rfl,Caller.Progress.refl _ _ _ _ _ _ _⟩

theorem Site.movement (h : Site ctx (l.scratch v) v.blobs.size i p s) (d : Records.Current l v caller s)
    (space : Caller.Space l v (frame caller)) (held : Caller.Borrow ctx.parent l v (frame caller))
    (valid : (l.buffers v).Valid v) (lt : i < v.blobs.size) :
    Movement ctx l v caller s (Multiply.out h.call.cpu) := by
  have back := Crypto.Kzg.BatchInverse.ARM64.Multiply.returned h.call
  refine ⟨h.registers.1.baseRegs,?_,((h.effect d space valid lt).scheduled ctx.parent).progress
    space held (Initialize.split space.room) (by change 72 ≤ 176;decide)⟩
  exact back.stack.trans h.enter.2.2.1

theorem cursorMovement (_h : Exit ctx (l.scratch v) v.blobs.size i p s) :
    Movement ctx l v caller s (next p s) := by
  rw [next,Loops.advance]
  exact ⟨by constructor <;> rfl,rfl,Caller.Progress.refl _ _ _ _ _ _ _⟩

theorem Turn.movement (h : Turn ctx v (l.scratch v) p i s body u)
    (d : Records.Current l v caller s) (space : Caller.Space l v (frame caller)) (held : Caller.Borrow ctx.parent l v (frame caller))
    (valid : (l.buffers v).Valid v) : Movement ctx l v caller s (next p u) := by
  cases h with
  | mk lt guard site walk exit =>
    have a : Movement ctx l v caller s (tested p s) := testMovement guard
    have b := site.movement (d.advance a space held) space held valid lt
    exact (a.trans b).trans (cursorMovement exit)

theorem Run.movement (h : Run ctx v (l.scratch v) p i s trace f)
    (d : Records.Current l v caller s) (space : Caller.Space l v (frame caller)) (held : Caller.Borrow ctx.parent l v (frame caller))
    (valid : (l.buffers v).Valid v) : Movement ctx l v caller s f := by
  induction h with
  | stop _ guard => exact testMovement guard
  | more turn _ ih =>
    have a := turn.movement d space held valid
    exact a.trans (ih (d.advance a space held))

#print axioms testMovement
#print axioms Site.movement
#print axioms cursorMovement
#print axioms Turn.movement
#print axioms Run.movement
end Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.WeightStage
