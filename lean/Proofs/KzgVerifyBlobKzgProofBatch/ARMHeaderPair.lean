import Proofs.KzgVerifyBlobKzgProofBatch.ARMHeaderTrace
import Proofs.KzgVerifyBlobKzgProofBatch.ARMTranscriptPair

set_option autoImplicit false
set_option maxRecDepth 44000
set_option maxHeartbeats 3200000

namespace Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Header
open Crypto.KzgVerifyBlobKzgProofBatch.Image
open Crypto.Kzg.VerifyBlobKzgProofBatch.Dispatch (Placement)
open Arm64 Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64 (writeWords writeWords_canRead)
open Transcript (work words Constants init initialized)
open Crypto.Baseline (Region Address)
open Crypto.Kzg.BatchImages.Workspace (Ready)
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.HMACSHA256.ARM64 (decodedEvents)

open Records (Context Events Trace)

structure Setup (ctx : Context) (w : Buffers) (v : Input) (time : Nat) (s : State) where
  header : Start ctx.profile ctx.base s w.scratch v.blobs.size
  loop : Records.Support ctx w v (time + 16) (out s)

structure Complete (ctx : Context) (w : Buffers) (v : Input) (a : Batch) (time : Nat)
    (s : State) (headLog : Events) (trace : Trace) (u : State) : Prop where
  header : LinkedExecution (fun _ : Unit => Calls.program ctx.profile ctx.base) s headLog (out s)
  length : headLog.length = 16
  records : Records.Complete ctx w v a (time + headLog.length) (out s) trace u
  stack : u.sp = s.sp

variable {ctx : Context} {w : Buffers} {v : Input} {batch : Batch} {time : Nat} {s t : State}

theorem Setup.stack (h : Setup ctx w v time s) :
    (out s).sp = s.sp :=
  (h.header.toEntry.result h.loop.valid.ready).2.2.2.2.1

theorem Setup.complete (h : Setup ctx w v time s) {trace : Trace} {u : State}
    (loop : Records.Complete ctx w v batch (time + 16) (out s) trace u) :
    Complete ctx w v batch time s (log s) trace u :=
  ⟨h.header.run h.loop.valid.ready,log_length s,by rw [log_length]; exact loop,
    loop.stack.trans h.stack⟩

theorem Setup.pair (h : Setup ctx w v time s) (g : Setup ctx w v time t)
    (stack : s.sp = t.sp)
    (left : Rows v w.scratch s.mem v.blobs.size batch)
    (right : Rows v w.scratch t.mem v.blobs.size batch) :
    ∃ headLog trace u z, Complete ctx w v batch time s headLog trace u ∧
      Complete ctx w v batch time t headLog trace z := by
  have start := h.header.toEntry.begin_loop h.loop.valid.ready left
  have other := g.header.toEntry.begin_loop g.loop.valid.ready right
  obtain ⟨trace,u,z,p,q⟩ := h.loop.pair g.loop (h.stack.trans (stack.trans g.stack.symm)) start other
  refine ⟨_,_,u,z,h.complete p,?_⟩
  rw [h.header.trace g.header stack]
  exact g.complete q

#print axioms Setup.stack
#print axioms Setup.complete
#print axioms Setup.pair
end Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Header
