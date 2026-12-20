import Proofs.KzgVerifyBlobKzgProofBatch.X86SeedLaunch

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

open Crypto.Kzg.FrMul.X86_64

theorem productFrame {base : Address} (c : Invocation base) (q : Address)
    (stack : ¬(scratchRegion c.cpu).Contains q)
    (away : ¬(resultRegion c.cpu).Contains q) :
    (Crypto.X86_64.byteView (Multiply.out c.cpu).mem).cells q = (Crypto.X86_64.byteView c.cpu.mem).cells q := by
  have ran := native_result c.cpu base c.inputs c.stackExtent c.resultExtent c.stackResult c.returnCanonical
  rw [Multiply.out,ran.memory]
  have h := BatchInverse.write_block (byteView (pushed c.cpu).mem) _ c.resultExtent rfl
    (outputWord (accumWords (reducedState c.cpu)))
  exact (h.frame q away).trans (Crypto.Kzg.BatchInverse.X86_64.Multiply.stack_effect c q stack)

theorem Site.effect (h : Site ctx (l.scratch v) v.blobs.size i p s) (d : Records.Current l v caller s)
    (space : Caller.Space l v (frame caller)) (valid : (l.buffers v).Valid v) (lt : i < v.blobs.size) :
    Caller.Effect l v (frame caller) (Crypto.X86_64.byteView s.mem) (Crypto.X86_64.byteView (Multiply.out h.call.cpu).mem) := by
  obtain ⟨_,_,sp,_,_,dst⟩ := h.enter
  apply space.slot (depth := 40) (by change 40 ≤ 3688;decide) (usable valid.ready lt p)
  intro q stack slot miss
  refine (productFrame h.call q ?_ (by rw [dst];exact miss)).trans ?_
  · change ¬(⟨h.call.cpu.regs.get .rsp - 40#64,40⟩ : Region).Contains q
    unfold PointArgs.sp at sp
    rw [sp,d.stack]
    exact stack
  · rw [h.cpu,entry,h.start.enter.2.2.2.2.2.2.2.1,byteView_write64]
    apply BlsPairingCheck.outside_store _ _ h.start.safe
    rw [PointArgs.sp,d.stack]
    exact slot

#print axioms productFrame
#print axioms Site.effect
end Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.WeightStage
