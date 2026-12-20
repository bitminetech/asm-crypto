import Proofs.KzgVerifyBlobKzgProofBatch.X86PointFrame

set_option autoImplicit false
set_option maxRecDepth 64000
set_option maxHeartbeats 18000000
namespace Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.PointFront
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
variable {p : Bool} {j : Linear} {rom : Rom}
open Initialize (Columns)
open Crypto.Kzg.VerifyBlobKzgProofBatch.Dispatch

open Tail (Held Passed)
open PointSetup (Kind)
open Differences (multiple)
variable {kind : Kind} {tr : Trace}

theorem MulRun.passed (run : MulRun ctx (l.scratch v) v.blobs.size i s tr t)
    (d : Tail.Current l v caller s) (valid : (l.buffers v).Valid v)
    (space : Caller.Space l v (frame caller)) (held : Caller.Borrow ctx.parent l v (frame caller)) :
    Passed ctx l v caller s t ∧ t.ms = none := by
  cases run with
  | mk h path effect bound =>
    refine ⟨?_,effect.live⟩
    apply (h.registers.trans (savedHeld effect.saved)).passed d (h.restored effect.sp) _ space held
    apply (h.effect d space).trans
    have room := valid.ready.space
    have ok := valid.ready.usable 524928 144 (by decide) (by omega)
    apply space.slot (depth := 1880) (by change 1880 ≤ 3688;decide) ok
    intro q stack _ miss
    apply effect.outside q _ miss
    rw [h.child d]
    exact stack

theorem SumRun.passed (run : SumRun ctx (l.scratch v) v.blobs.size i p s tr t)
    (d : Tail.Current l v caller s) (valid : (l.buffers v).Valid v)
    (space : Caller.Space l v (frame caller)) (held : Caller.Borrow ctx.parent l v (frame caller))
    (lt : p = false → i < v.blobs.size) :
    Passed ctx l v caller s t ∧ t.ms = none := by
  cases run with
  | mk h path effect bound =>
    refine ⟨?_,effect.live⟩
    apply (h.registers.trans (savedHeld effect.saved)).passed d (h.restored effect.sp) _ space held
    apply (h.effect d space).trans
    have room := valid.ready.space
    have ok := valid.ready.usable (Addition.output p v.blobs.size i) 144
      (by cases p <;> simp [Addition.output,Differences.cm]; omega)
      (by cases p <;> simp [Addition.output,Differences.cm] at lt ⊢ <;> omega)
    apply space.slot (depth := 1384) (by change 1384 ≤ 3688;decide) ok
    intro q stack _ miss
    apply effect.outside q _ miss
    rw [h.child d]
    exact stack

#print axioms MulRun.passed
#print axioms SumRun.passed
end Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.PointFront
