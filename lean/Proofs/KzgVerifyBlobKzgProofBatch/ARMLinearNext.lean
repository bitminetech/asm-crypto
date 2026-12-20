import Proofs.KzgVerifyBlobKzgProofBatch.ARMLinearProgress

set_option autoImplicit false
set_option maxRecDepth 64000
set_option maxHeartbeats 18000000
namespace Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.LinearStage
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
open Crypto.Kzg.G1Lincomb.ARM64 (Rom)
open LinearArgs (ops offset call written)
variable {p : Bool} {trace : Trace} {seg : Segment} {j : Linear} {rom : Rom}

open Arm64 Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64 (decodedEvents)
open Crypto.Poly1305.ARM64 (checkStraightLine)
open Crypto.ARM64.Linked (LinkedExecution)


theorem Continue.products (h : Continue ctx (l.scratch v) false s) :
    Fixed s (resume false s) ∧ ((resume false s).readReg64 .x26).toNat = 0 ∧ (resume false s).status = .Running := by
  refine ⟨?_,?_,(effect false s).2.2.1.trans h.live⟩
  · constructor <;> rfl
  · rfl

theorem Continue.movement (h : Continue ctx (l.scratch v) false s) :
    Movement ctx l v caller s (resume false s) := by
  refine ⟨h.products.1,(effect false s).2.1,?_⟩
  rw [(effect false s).2.2.2]
  exact Caller.Progress.refl _ _ _ _ _ _ _

theorem Advance.movement (h : Advance ctx rom false v (l.scratch v) a s seg u)
    (d : Records.Current l v caller s) (valid : (l.buffers v).Valid v)
    (space : Caller.Space l v (frame caller)) (held : Caller.Borrow ctx.parent l v (frame caller)) :
    Movement ctx l v caller s u := by
  cases h with
  | mk run next =>
    have m := run.movement d valid space held
    exact m.trans (next.movement)

theorem Advance.products (h : Advance ctx rom false v (l.scratch v) a s seg u)
    (d : Records.Current l v caller s) (valid : (l.buffers v).Valid v)
    (space : Caller.Space l v (frame caller)) (held : Caller.Borrow ctx.parent l v (frame caller)) (before : Weights.Powers v (l.scratch v) s.mem a) :
    WeightStage.Position ctx l v caller true 0 u := by
  have here := d.advance (h.movement d valid space held) space held
  have pos := (h.result valid.ready before).2.1
  cases h with
  | mk run next =>
    exact ⟨here,pos,next.products.2.1,by simp,by simp,next.products.2.2⟩

#print axioms Continue.products
#print axioms Continue.movement
#print axioms Advance.movement
#print axioms Advance.products
end Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.LinearStage
