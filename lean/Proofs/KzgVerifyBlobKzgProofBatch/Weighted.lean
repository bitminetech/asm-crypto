import Proofs.KzgVerifyBlobKzgProofBatch.LinearFrame

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 2800000
namespace Crypto.Kzg.VerifyBlobKzgProofBatch.Weights

open Crypto.Baseline (Address Region)
open Crypto.Kzg.BatchImages.Workspace (slot Ready Usable)
open Crypto.Kzg.BatchInverse (residue scalar_same)
open Crypto.Kzg.FrInverse (encode encodeValue)
open Crypto.Kzg.FrSub (ScalarBytes)
open Transcript (randomSlot randomValue Randomized Writes)
open EthLib.Base.ByteOrder (toLE)
open EthLib.Cryptography.Bls (Fr)
open EthLib.Cryptography.Kzg (computePowers size_computePowers)

def phase (second : Bool) : Linear := if second then .products else .proofs

def Before (second : Bool) (v : Input) (r : Region) (m : Arm64.Memory) (a : Batch) :=
  if second then Invariant true v r m a v.blobs.size else Powers v r m a

structure Weighted (v : Input) (r : Region) (m : Arm64.Memory) (a : Batch) : Prop
    extends Powers v r m a where
  proofs : Output .proofs r m a
  products : Output .products r m a

def After (second : Bool) (v : Input) (r : Region) (m : Arm64.Memory) (a : Batch) :=
  if second then Weighted v r m a else Invariant true v r m a 0

variable {v : Input} {r : Region} {m t : Arm64.Memory} {a : Batch} {p : Bool}

theorem Before.inputs (h : Before p v r m a) (ready : Ready r v.capacity v.blobs.size)
    (header : Header r v.blobs.size t) (frame : Frame (phase p) r v.blobs.size m t) :
    Inputs (phase p) r v.blobs.size t a := by
  cases p
  · exact Powers.inputs (Powers.preserve h ready frame) header
  · change Products v r m a v.blobs.size ∧ First r m v.blobs.size a at h
    exact (h.1.preserve ready frame).inputs header

theorem Before.result (h : Before p v r m a) (ready : Ready r v.capacity v.blobs.size)
    (out : Output (phase p) r t a) (frame : Frame (phase p) r v.blobs.size m t) :
    After p v r t a := by
  cases p
  · have power := Powers.preserve h ready frame
    exact And.intro power.start ((first_iff power.rows.aligned).mp out)
  · change Products v r m a v.blobs.size ∧ First r m v.blobs.size a at h
    have first := (first_iff h.1.rows.aligned).mpr h.2
    exact Weighted.mk (h.1.toPowers.preserve ready frame)
      (first.preserve ready frame (by decide)) out

theorem After.keep (h : After p v r m a) (ready : Ready r v.capacity v.blobs.size)
    (same : ∀ q, r.Contains q → t.cells q = m.cells q) : After p v r t a := by
  cases p
  · exact Invariant.keep (p := true) h ready same
  · change Weighted v r m a at h
    have frame : Frame .differences r v.blobs.size m t :=
      Frame.of_result ready fun q hit _ => same q hit
    exact Weighted.mk (h.toPowers.preserve ready frame)
      (h.proofs.preserve ready frame (by decide)) (h.products.preserve ready frame (by decide))

#print axioms Before.inputs
#print axioms Before.result
#print axioms After.keep

end Crypto.Kzg.VerifyBlobKzgProofBatch.Weights
