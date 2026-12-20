import Proofs.KzgVerifyBlobKzgProofBatch.ARMRandomSite

set_option autoImplicit false
set_option maxRecDepth 52000
set_option maxHeartbeats 5000000
namespace Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.HashStage
open Crypto.Baseline (Address Region Authority BorrowScope)
open Crypto.Kzg.VerifyBlobKzgProofBatch.Dispatch (Placement)
open Arm64 (State)
open Crypto.ARM64.Imported (InstructionObservation)
open Crypto.ARM64.Imported (BorrowEnvironment)


open Records (Context Events)
open Transcript (work request digest Message)
open NativeHash (Log Run Resources stackArea)
open Crypto.HMACSHA256 (EncodedByteList)
open Crypto.Kzg.FrFromDigest (digestAt)
open Crypto.Kzg.BatchImages.Workspace (Ready)
open RandomArgs (Start)
variable {ctx : Context} {r : Region} {n : Nat} {a : Batch} {s t u z : State} {v : Input}
  {l k : Log}

theorem Site.public (h : Site ctx r n a s) (g : Site ctx r n a t)
    (stack : s.sp = t.sp)
    (left : Run (target ctx) (request a) h.auth (fast ctx) (entry ctx s) u l)
    (right : Run (target ctx) (request a) g.auth (fast ctx) (entry ctx t) z k) :
    l = k := by
  obtain ⟨_,_,link,src,dst,sp,_⟩ := h.start.enter
  obtain ⟨_,_,link',src',dst',sp',_⟩ := g.start.enter
  exact left.public right rfl rfl (sp.trans (stack.trans sp'.symm))
    (src.trans src'.symm) (dst.trans dst'.symm) (link.trans link'.symm)

theorem Site.pair (h : Site ctx r v.blobs.size a s) (g : Site ctx r v.blobs.size a t)
    (stack : s.sp = t.sp) (ready : Ready r v.capacity v.blobs.size)
    (extent : 24 + 131072 * v.blobs.size < 2^64)
    (left : Rows v r s.mem v.blobs.size a)
    (right : Rows v r t.mem v.blobs.size a)
    (bytes : EncodedByteList s.mem (work r v.blobs.size).base (request a))
    (other : EncodedByteList t.mem (work r v.blobs.size).base (request a)) :
    ∃ headLog body u z, Complete (v := v) h headLog body u ∧ Complete (v := v) g headLog body z := by
  have msg := Transcript.layout ready left.toPrefix.aligned extent
  obtain ⟨u,l,one⟩ := h.run msg bytes
  obtain ⟨z,k,two⟩ := g.run msg other
  have eq := h.public g stack one two
  subst k
  refine ⟨_,_,u,z,h.finish ready left one,?_⟩
  have same : front ctx s = front ctx t := h.start.trace g.start stack
  rw [same]
  exact g.finish ready right two

theorem paired_hash {w : Buffers} {time : Nat} {aLog : Records.Events} {trace : Records.Trace} {i j : State}
    (left : Header.Complete ctx w v a time i aLog trace s)
    (right : Header.Complete ctx w v a time j aLog trace t)
    (stack : i.sp = j.sp) (valid : w.Valid v)
    (extent : 24 + 131072 * v.blobs.size < 2^64)
    (h : Site ctx w.scratch v.blobs.size a s) (g : Site ctx w.scratch v.blobs.size a t) :
    ∃ headLog body u z, Complete (v := v) h headLog body u ∧ Complete (v := v) g headLog body z :=
  h.pair g (left.stack.trans (stack.trans right.stack.symm)) valid.ready extent
    left.records.rows right.records.rows left.records.encoded right.records.encoded

#print axioms Site.public
#print axioms Site.pair
#print axioms paired_hash
end Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.HashStage
