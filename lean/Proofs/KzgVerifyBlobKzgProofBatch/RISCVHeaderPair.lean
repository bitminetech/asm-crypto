import Proofs.KzgVerifyBlobKzgProofBatch.RISCVHeaderTrace
import Proofs.KzgVerifyBlobKzgProofBatch.RISCVTranscriptPair

set_option autoImplicit false
set_option maxRecDepth 44000
set_option maxHeartbeats 3200000

namespace Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Header
open Crypto.KzgVerifyBlobKzgProofBatch.Image
open Crypto.Kzg.VerifyBlobKzgProofBatch.Dispatch (Placement)
open Crypto.RISCV64 (CPU Addr)
open Crypto.Poly1305.RISCV64 (execute execute_append)
open Transcript (work words Constants init initialized)
open Crypto.Baseline (Region Address)
open Crypto.Kzg.BatchImages.Workspace (Ready)
open Crypto.Poly1305.RISCV64 (CodeGrants)
open Crypto.AES128CTR.RISCV64 (observations DataGrants)
open Crypto.AES128CTR.RISCV64.Op (core)
open PointArgs (Path)

open Records (Context Events Trace)

structure Setup (ctx : Context) (w : Buffers) (v : Input) (time : Nat) (s : CPU) where
  header : Start ctx.profile ctx.base s w.scratch v.blobs.size
  loop : Records.Support ctx w v (time + 38) (out s)

structure Complete (ctx : Context) (w : Buffers) (v : Input) (a : Batch) (time : Nat)
    (s : CPU) (headLog : Events) (trace : Trace) (u : CPU) : Prop where
  header : Path ctx.profile ctx.base s headLog (out s)
  length : headLog.length = 38
  records : Records.Complete ctx w v a (time + headLog.length) (out s) trace u
  stack : u.reg 2 = s.reg 2

variable {ctx : Context} {w : Buffers} {v : Input} {batch : Batch} {time : Nat} {s t : CPU}

theorem Setup.stack (h : Setup ctx w v time s) :
    (out s).reg 2 = s.reg 2 :=
  (h.header.toEntry.result h.loop.valid.ready).2.2.2.2.1

theorem Setup.complete (h : Setup ctx w v time s) {trace : Trace} {u : CPU}
    (loop : Records.Complete ctx w v batch (time + 38) (out s) trace u) :
    Complete ctx w v batch time s (log s) trace u :=
  ⟨h.header.run,log_length s,by rw [log_length]; exact loop,
    loop.stack.trans h.stack⟩

theorem Setup.pair (h : Setup ctx w v time s) (g : Setup ctx w v time t)
    (stack : s.reg 2 = t.reg 2)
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
end Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Header
