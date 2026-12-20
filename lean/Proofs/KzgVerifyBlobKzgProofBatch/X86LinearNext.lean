import Proofs.KzgVerifyBlobKzgProofBatch.X86LinearProgress

set_option autoImplicit false
set_option maxRecDepth 64000
set_option maxHeartbeats 18000000
namespace Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.LinearStage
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
open Crypto.Kzg.G1Lincomb.X86_64 (Rom)
open LinearArgs (ops offset call written)
variable {p : Bool} {trace : Trace} {seg : Segment} {j : Linear} {rom : Rom}

open X86
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.Kzg.CellChallenge.X86_64 (eventsFor)
open Crypto.Kzg.Challenge.X86_64 (store_imm_q)


theorem Continue.products (h : Continue ctx (l.scratch v) false s) :
    Fixed s (resume false s) ∧ (Loops.index (resume false s)).toNat = 0 ∧ (resume false s).ms = none := by
  refine ⟨?_,?_,?_⟩
  · constructor <;> simp (disch := exact h.live) [resume,reset,execute,fromReg,store_imm_q]
  · rw [Loops.index,Loops.addr,(effect h).2.1,(effect h).2.2,show (80 : Val) = 80#64 by rfl,
      Crypto.X86_64.read64_write64]
    rfl
  · simp (disch := exact h.live) [resume,reset,execute,fromReg,store_imm_q,h.live]

theorem Continue.movement (h : Continue ctx (l.scratch v) false s)
    (d : Records.Current l v caller s) (space : Caller.Space l v (frame caller)) :
    Movement ctx l v caller s (resume false s) := by
  refine ⟨h.products.1,(effect h).2.1,?_⟩
  rw [(effect h).2.2,byteView_write64,d.stack]
  exact space.store (Initialize.split space.room) (off := 80) (by decide) (by decide) _

theorem Advance.movement (h : Advance ctx rom false v (l.scratch v) a s seg u)
    (d : Records.Current l v caller s) (valid : (l.buffers v).Valid v)
    (space : Caller.Space l v (frame caller)) (held : Caller.Borrow ctx.parent l v (frame caller)) :
    Movement ctx l v caller s u := by
  cases h with
  | mk run next =>
    have m := run.movement d valid space held
    exact m.trans (next.movement (d.advance m space held) space)

theorem Advance.products (h : Advance ctx rom false v (l.scratch v) a s seg u)
    (d : Records.Current l v caller s) (valid : (l.buffers v).Valid v)
    (space : Caller.Space l v (frame caller)) (held : Caller.Borrow ctx.parent l v (frame caller)) (before : Weights.Powers v (l.scratch v) (Crypto.X86_64.byteView s.mem) a) :
    WeightStage.Position ctx l v caller true 0 u := by
  have here := d.advance (h.movement d valid space held) space held
  have pos := (h.result valid.ready before).2.1
  cases h with
  | mk run next =>
    exact ⟨here,pos,next.products.2.1,by simp,next.products.2.2⟩

#print axioms Continue.products
#print axioms Continue.movement
#print axioms Advance.movement
#print axioms Advance.products
end Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.LinearStage
