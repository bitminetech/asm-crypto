import Proofs.KzgVerifyBlobKzgProofBatch.ListBuffer
import Proofs.KzgVerifyBlobKzgProof.Layout

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 2800000

namespace Crypto.Kzg.VerifyBlobKzgProofBatch.Caller
open Crypto.Baseline (Address Region)
open Crypto.BlsMillerLoop (Stack Within)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside)

structure Layout where
  settings : Address
  blobs : ListBuffer
  commitments : ListBuffer
  proofs : ListBuffer
  work : Address
  valid : Address

def Layout.setup (l : Layout) : Region := ⟨l.settings,1198368⟩
def Layout.out (l : Layout) : Region := ⟨l.valid,8⟩
def Layout.scratch (l : Layout) (v : Input) : Region := ⟨l.work,v.capacity⟩
def Layout.header (l : Layout) : Region := ⟨l.work,8⟩

inductive Source where
  | settings | blobs | commitments | proofs

def Layout.source (l : Layout) : Source → Region
  | .settings => l.setup
  | .blobs => l.blobs.area
  | .commitments => l.commitments.area
  | .proofs => l.proofs.area

def Layout.buffers (l : Layout) (v : Input) : Buffers :=
  ⟨l.blobs.payload 131072 v.blobs.size, l.commitments.payload 48 v.commitments.size,
    l.proofs.payload 48 v.proofs.size, l.scratch v⟩

structure Valid (l : Layout) (v : Input) : Prop where
  settings : l.setup.Valid
  aligned : l.settings.toNat % 8 = 0
  blobs : l.blobs.Valid 131072 v.blobs.size
  commitments : l.commitments.Valid 48 v.commitments.size
  proofs : l.proofs.Valid 48 v.proofs.size
  storage : (l.scratch v).Valid
  header : 8 ≤ v.capacity
  capacity : v.capacity < 2^64
  workAligned : l.work.toNat % 8 = 0
  out : l.out.Valid
  outAligned : l.valid.toNat % 8 = 0
  disjoint : (l.scratch v).Disjoint l.out
  stable : ∀ i, (l.source i).Disjoint (l.scratch v)
  output : ∀ i, (l.source i).Disjoint l.out

structure Space (l : Layout) (v : Input) (k : Stack) : Prop where
  valid : Valid l v
  room : k.fits
  inputs : ∀ i, k.full.Disjoint (l.source i)
  scratch : k.full.Disjoint (l.scratch v)
  out : k.full.Disjoint l.out

variable {l : Layout} {v : Input}

theorem Valid.extent (h : Valid l v) : 24 + 131072 * v.blobs.size < 2^64 := h.blobs.extent

theorem Valid.header_in (h : Valid l v) : Within l.header (l.scratch v) := by
  have eq : l.header = regionSlice (l.scratch v) 0 8 := by simp [Layout.header,Layout.scratch,regionSlice]
  rw [eq]
  exact regionSlice_inside _ _ _ h.storage (by simpa [Layout.scratch] using h.header)

theorem Valid.buffers (h : Valid l v) (space : BatchResult.required v.blobs.size ≤ v.capacity)
    (keys : v.commitments.size = v.blobs.size) (proofs : v.proofs.size = v.blobs.size) :
    (l.buffers v).Valid v := by
  refine ⟨⟨h.storage,h.workAligned,Nat.le_refl _,space⟩,keys,proofs,Nat.le_refl _,h.blobs.payload,
    h.blobs.separate (h.stable .blobs),?_,h.commitments.payload,h.commitments.alignment,
    h.commitments.separate (h.stable .commitments),?_,h.proofs.payload,h.proofs.alignment,
    h.proofs.separate (h.stable .proofs)⟩
  · exact (congrArg (48 * ·) keys.symm).le
  · exact (congrArg (48 * ·) proofs.symm).le

#print axioms Valid.extent
#print axioms Valid.header_in
#print axioms Valid.buffers
end Crypto.Kzg.VerifyBlobKzgProofBatch.Caller
