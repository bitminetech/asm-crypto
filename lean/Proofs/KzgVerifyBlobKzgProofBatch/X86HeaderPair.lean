import Proofs.KzgVerifyBlobKzgProofBatch.X86HeaderTrace
import Proofs.KzgVerifyBlobKzgProofBatch.X86TranscriptPair

set_option autoImplicit false
set_option maxRecDepth 44000
set_option maxHeartbeats 3200000

namespace Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.Header
open Crypto.KzgVerifyBlobKzgProofBatch.Image
open Crypto.Kzg.VerifyBlobKzgProofBatch.Dispatch (Placement)
open X86
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.X86_64 (byteView byteView_read64 byteView_write64)
open Crypto.Poly1305.X86_64 (execute_append)
open Transcript (work words Constants init initialized)
open Crypto.Baseline (Region Address)
open Crypto.Kzg.BatchImages.Workspace (Ready)
open Crypto.X86_64.Linked (LinkedReplay CodeAuthority)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.Kzg.CellChallenge.X86_64 (eventsFor)

open Records (Context Events Trace)

structure Setup (ctx : Context) (w : Buffers) (v : Input) (time : Nat) (s : Cpu) where
  header : Start ctx.profile ctx.base ctx.adx ctx.auth s w.scratch v.blobs.size
  loop : Records.Support ctx w v (time + 19) (out s)

structure Complete (ctx : Context) (w : Buffers) (v : Input) (a : Batch) (time : Nat)
    (s : Cpu) (headLog : Events) (trace : Trace) (u : Cpu) : Prop where
  header : LinkedReplay (Block.family (Calls.bytes ctx.adx ctx.profile) ctx.base) ctx.auth s headLog (out s)
  length : headLog.length = 19
  records : Records.Complete ctx w v a (time + headLog.length) (out s) trace u
  stack : PointArgs.sp u = PointArgs.sp s

variable {ctx : Context} {w : Buffers} {v : Input} {batch : Batch} {time : Nat} {s t : Cpu}

theorem Setup.stack (h : Setup ctx w v time s) :
    PointArgs.sp (out s) = PointArgs.sp s :=
  (h.header.toEntry.result h.loop.valid.ready).2.2.1

theorem Setup.complete (h : Setup ctx w v time s) {trace : Trace} {u : Cpu}
    (loop : Records.Complete ctx w v batch (time + 19) (out s) trace u) :
    Complete ctx w v batch time s (log s) trace u :=
  ⟨h.header.run,log_length s,by rw [log_length]; exact loop,
    loop.stack.trans h.stack⟩

theorem Setup.pair (h : Setup ctx w v time s) (g : Setup ctx w v time t)
    (stack : PointArgs.sp s = PointArgs.sp t)
    (left : Rows v w.scratch (byteView s.mem) v.blobs.size batch)
    (right : Rows v w.scratch (byteView t.mem) v.blobs.size batch) :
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
end Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.Header
