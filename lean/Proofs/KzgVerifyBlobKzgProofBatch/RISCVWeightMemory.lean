import Proofs.KzgVerifyBlobKzgProofBatch.RISCVSeedLaunch

set_option autoImplicit false
set_option maxRecDepth 64000
set_option maxHeartbeats 18000000
namespace Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.WeightStage
open Records (Context Events Movement)
open Crypto.Baseline (Address Region Authority BorrowScope)
open Initialize (frame)
open Validation (Tables)
open Crypto.RISCV64 (CPU)

variable {ctx : Context} {l : Caller.Layout} {v : Input} {caller s t u f z : CPU}
    {i time : Nat} {y : Bool} {xs es : Events} {b : BlobRow} {r : PointRow}

open Weights (cell array Literal usable)
open Crypto.KzgVerifyBlobKzgProofBatch.Image
variable {a : Batch} {e : Events} {log : Initial.Trace}
open Crypto.Kzg.VerifyBlobKzgProofBatch.Dispatch
variable {p : Bool} {trace : Trace} {body : Multiply.Log}

open Crypto.Kzg.FrMul.RISCV64

theorem productFrame {base : Address} (c : Invocation base) (q : Address)
    (stack : ¬(stackRegion c.cpu).Contains q)
    (away : ¬(resultRegion c.cpu).Contains q) :
    (Multiply.out c.cpu).mem.cells q = c.cpu.mem.cells q := by
  obtain ⟨w,run⟩ := serial_effect _ c.inputs
  rw [Multiply.out,run.memory]
  exact ((BatchInverse.stored_limbs _ _ c.regions.result rfl w).frame q away).trans
    (Crypto.Kzg.BatchInverse.RISCV64.Multiply.stack_effect c q stack)

theorem Site.effect (h : Site ctx (l.scratch v) v.blobs.size i p s) (d : Records.Current l v caller s)
    (space : Caller.Space l v (frame caller)) (valid : (l.buffers v).Valid v) (lt : i < v.blobs.size) :
    Caller.Effect l v (frame caller) s.mem (Multiply.out h.call.cpu).mem := by
  obtain ⟨_,_,sp,_,_,dst⟩ := h.enter
  apply space.slot (depth := 80) (by change 80 ≤ 3904;decide) (usable valid.ready lt p)
  intro q stack _ miss
  refine (productFrame h.call q ?_ (by rw [dst];exact miss)).trans ?_
  · change ¬(⟨h.call.cpu.reg 2 - 80#64,80⟩ : Region).Contains q
    rw [sp,d.stack]
    simpa [Crypto.BlsMillerLoop.Stack.child,frame] using stack
  · rw [h.cpu,entry,h.start.enter.2.2.2.2.2.2.2]


#print axioms productFrame
#print axioms Site.effect
end Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.WeightStage
