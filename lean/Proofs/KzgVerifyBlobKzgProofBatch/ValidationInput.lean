import Proofs.KzgVerifyBlobKzgProofBatch.RowOutcome

set_option autoImplicit false
namespace Crypto.Kzg.VerifyBlobKzgProofBatch
open Crypto.Baseline (Region)
open Crypto.Kzg.BatchImages.Workspace (Ready)
open EthLib.Cryptography.Kzg (Blob Bytes48)

structure Buffers where
  blobs : Region
  commitments : Region
  proofs : Region
  scratch : Region

namespace Buffers

def layout (w : Buffers) (v : Input) (i : Nat) : Hash.Layout :=
  ⟨⟨w.blobs,w.scratch,v.capacity,v.blobs.size,i⟩,w.commitments⟩

structure Valid (w : Buffers) (v : Input) : Prop where
  ready : Ready w.scratch v.capacity v.blobs.size
  commitments : v.commitments.size = v.blobs.size
  proofs : v.proofs.size = v.blobs.size
  bytes : 131072*v.blobs.size ≤ w.blobs.bytes
  blobs : w.blobs.Valid
  separate : w.blobs.Disjoint w.scratch
  cs : 48*v.blobs.size ≤ w.commitments.bytes
  keys : w.commitments.Valid
  keyAligned : w.commitments.base.toNat % 8 = 0
  keyFree : w.commitments.Disjoint w.scratch
  ps : 48*v.blobs.size ≤ w.proofs.bytes
  signatures : w.proofs.Valid
  proofAligned : w.proofs.base.toNat % 8 = 0
  proofFree : w.proofs.Disjoint w.scratch

variable {w : Buffers} {v : Input} {i : Nat} {m t : Arm64.Memory} {a : Batch}

theorem Valid.start (h : w.Valid v) : Rows v w.scratch m 0 empty :=
  Rows.start h.ready.enough h.commitments h.proofs

theorem Valid.blob (h : w.Valid v) (lt : i < v.blobs.size) : (w.layout v i).row.Valid :=
  ⟨h.ready,lt,h.bytes,h.blobs,h.separate⟩

theorem Valid.point (h : w.Valid v) (lt : i < v.blobs.size) (proof : Bool) :
    ((w.layout v i).row.point (if proof then w.proofs else w.commitments) proof).Valid := by
  cases proof
  · exact ⟨h.ready,lt,h.cs,h.keys,h.keyAligned,h.keyFree⟩
  · exact ⟨h.ready,lt,h.ps,h.signatures,h.proofAligned,h.proofFree⟩

def Valid.key (h : w.Valid v) (lt : i < v.blobs.size) : Bytes48 :=
  v.commitments[i]'(lt.trans_eq h.commitments.symm)

def Valid.proof (h : w.Valid v) (lt : i < v.blobs.size) : Bytes48 :=
  v.proofs[i]'(lt.trans_eq h.proofs.symm)

theorem Valid.step (h : w.Valid v) (lt : i < v.blobs.size) (pre : Rows v w.scratch m i a)
    (walk : Checked (w.layout v i).row v.blobs[i] (h.key lt) (h.proof lt) m t none) :
    ∃ next, Rows v w.scratch t (i+1) next := by
  have cur : Current v (w.layout v i).row m a := ⟨h.blob lt,rfl,rfl,pre⟩
  exact ((cur.outcome (k := none) (t := t) walk).resolve_left (by rintro ⟨_,e,_⟩;cases e)).2

theorem Valid.failed (h : w.Valid v) (lt : i < v.blobs.size) (pre : Rows v w.scratch m i a)
    {k : Check}
    (walk : Checked (w.layout v i).row v.blobs[i] (h.key lt) (h.proof lt) m t (some k)) :
    Failed v i a k := by
  have cur : Current v (w.layout v i).row m a := ⟨h.blob lt,rfl,rfl,pre⟩
  obtain ⟨_,eq,bad,_⟩ := (cur.outcome (k := some k) (t := t) walk).resolve_right (by rintro ⟨e,_⟩;cases e)
  cases eq
  exact bad

#print axioms Valid.start
#print axioms Valid.blob
#print axioms Valid.point
#print axioms Valid.step
#print axioms Valid.failed
end Buffers
end Crypto.Kzg.VerifyBlobKzgProofBatch
