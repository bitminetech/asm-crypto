import Proofs.KzgVerifyBlobKzgProofBatch.ARMSeedLaunch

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

open Crypto.Kzg.FrMul.ARM64

theorem productFrame {base : Address} (c : Invocation base) (q : Address)
    (away : ¬(resultRegion c.cpu).Contains q) :
    (Multiply.out c.cpu).mem.cells q = c.cpu.mem.cells q := by
  obtain ⟨w,ram,_⟩ := serial_effect c.cpu (Crypto.Kzg.BatchInverse.ARM64.Multiply.operands c)
  rw [Multiply.out,execute,ram]
  exact (BatchInverse.stored_limbs _ _ c.resultValid rfl w).frame q away

theorem Site.effect (h : Site ctx (l.scratch v) v.blobs.size i p s) (_d : Records.Current l v caller s)
    (space : Caller.Space l v (frame caller)) (valid : (l.buffers v).Valid v) (lt : i < v.blobs.size) :
    Caller.Effect l v (frame caller) s.mem (Multiply.out h.call.cpu).mem := by
  obtain ⟨_,_,sp,_,_,dst⟩ := h.enter
  apply space.slot (depth := 0) (by change 0 ≤ 3856;decide) (usable valid.ready lt p)
  intro q _ _ miss
  refine (productFrame h.call q (by rw [dst];exact miss)).trans ?_
  · rw [h.cpu,entry,h.start.enter.2.2.2.2.2.2.2.1]


#print axioms productFrame
#print axioms Site.effect
end Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.WeightStage
