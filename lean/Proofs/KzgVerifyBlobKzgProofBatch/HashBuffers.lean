import Proofs.KzgVerifyBlobKzgProofBatch.BlobRow
import Proofs.KzgVerifyBlobKzgProof.HashBuffers

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 3000000

namespace Crypto.Kzg.VerifyBlobKzgProofBatch.Hash
open Crypto.Baseline (Address Region)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside stackRegion stackRegion_valid
  regionSlices_disjoint)
open Crypto.Kzg.VerifyBlobKzgProof (vectorEqual)
open Crypto.ChaCha20 (readBytes)
open EthLib.Cryptography.Kzg (Blob Bytes48)

structure Layout where
  row : BlobRow
  commitments : Region

def Layout.source (l : Layout) := l.row.source
def Layout.commit (l : Layout) := (l.row.point l.commitments false).source
def Layout.hashWork (l : Layout) := regionSlice l.row.temp 8 131232
def Layout.hashHeader (l : Layout) := regionSlice l.row.temp 0 8

def reads (l : Layout) (r : Region) :=
  r = l.source ∨ r = l.commit ∨ r = l.hashHeader

def writes (l : Layout) (sp : Address) (d : Nat) (r : Region) :=
  r = l.row.z ∨ r = l.hashWork ∨ r = stackRegion sp d

structure Ready (l : Layout) (sp : Address) (d : Nat) : Prop where
  blob : l.row.Valid
  aligned : l.row.input.base.toNat % 8 = 0
  key : (l.row.point l.commitments false).Valid
  room : d ≤ sp.toNat
  stackBlob : (stackRegion sp d).Disjoint l.row.input
  stackKey : (stackRegion sp d).Disjoint l.commitments
  scratch : (stackRegion sp d).Disjoint l.row.scratch

structure Buffers (l : Layout) (sp : Address) (d : Nat) : Prop where
  input : ∀ r, reads l r → r.Valid
  output : ∀ r, writes l sp d r → r.Valid
  borrow : ∀ x, writes l sp d x → ∀ r, reads l r → x.Disjoint r
  zWork : l.row.z.Disjoint l.hashWork
  frameZ : (stackRegion sp d).Disjoint l.row.z
  frameWork : (stackRegion sp d).Disjoint l.hashWork

variable {l : Layout} {sp : Address} {d : Nat}

theorem Ready.alignment (s : Ready l sp d) :
    l.source.base.toNat % 8 = 0 ∧ l.commit.base.toNat % 8 = 0 ∧
    l.row.z.base.toNat % 8 = 0 ∧ l.hashWork.base.toNat % 8 = 0 := by
  refine ⟨?_,s.key.source_info.2.1,s.blob.work.2.1.aligned,?_⟩
  · have := s.aligned
    simp only [Layout.source,BlobRow.source,regionSlice,BitVec.toNat_add,BitVec.toNat_ofNat]
    omega
  · have a : l.row.temp.base.toNat % 8 = 0 := s.blob.work.1.aligned
    simp only [Layout.hashWork,regionSlice,BitVec.toNat_add,BitVec.toNat_ofNat]
    omega

theorem Ready.buffers (s : Ready l sp d) : Buffers l sp d := by
  have temp : l.row.temp.Valid := s.blob.work.1.valid
  have work : ∀ p, l.hashWork.Contains p → l.row.temp.Contains p :=
    regionSlice_inside _ _ _ temp (by change 8 + 131232 ≤ 393216;decide)
  have hdr : ∀ p, l.hashHeader.Contains p → l.row.temp.Contains p :=
    regionSlice_inside _ _ _ temp (by change 0 + 8 ≤ 393216;decide)
  have clear : l.row.temp.Disjoint l.row.z := s.blob.work.2.2.2.2.1
  have inside : ∀ x, writes l sp d x → ∀ p, x.Contains p →
      l.row.scratch.Contains p ∨ (stackRegion sp d).Contains p := by
    rintro x (rfl|rfl|rfl) p hit
    · exact .inl (s.blob.work.2.1.inside p hit)
    · exact .inl (s.blob.work.1.inside p (work p hit))
    · exact .inr hit
  refine ⟨?_,?_,?_,fun p x => clear p ⟨work p x.2,x.1⟩,
    fun p x => s.scratch p ⟨x.1,s.blob.work.2.1.inside p x.2⟩,
    fun p x => s.scratch p ⟨x.1,s.blob.work.1.inside p (work p x.2)⟩⟩
  · rintro r (rfl|rfl|rfl)
    · exact s.blob.slice.1
    · exact s.key.source_info.1
    · exact regionSlice_valid _ _ _ temp (by change 0 + 8 ≤ 393216;decide)
  · rintro r (rfl|rfl|rfl)
    · exact s.blob.work.2.1.valid
    · exact regionSlice_valid _ _ _ temp (by change 8 + 131232 ≤ 393216;decide)
    · exact stackRegion_valid _ _ s.room
  · rintro x hx r (rfl|rfl|rfl) p ⟨hit,read⟩
    · have input := s.blob.slice.2 p read
      exact (inside x hx p hit).elim (fun a => s.blob.separate p ⟨input,a⟩) (fun a => s.stackBlob p ⟨a,input⟩)
    · have input := s.key.source_info.2.2 p read
      exact (inside x hx p hit).elim (fun a => s.key.separate p ⟨input,a⟩) (fun a => s.stackKey p ⟨a,input⟩)
    · rcases hx with rfl|rfl|rfl
      · exact clear p ⟨hdr p read,hit⟩
      · exact regionSlices_disjoint l.row.temp 0 8 8 131232 temp (by decide) (by change 8 + 131232 ≤ 393216;decide) p ⟨read,hit⟩
      · exact s.scratch p ⟨hit,s.blob.work.1.inside p (hdr p read)⟩

structure Data (l : Layout) (b : Blob) (c : Bytes48) (m : Arm64.Memory) : Prop where
  blob : readBytes m l.source.base 131072 = b
  commitment : readBytes m l.commit.base 48 = c

variable {b : Blob} {c : Bytes48} {m : Arm64.Memory}

theorem Data.source_bytes (h : Data l b c m) (i : Fin 131072) :
    m.read8 (l.source.base + BitVec.ofNat 64 i.val) = (ByteArray.mk b.toArray)[i.val]!.toBitVec :=
  vectorEqual m l.source.base i h.blob

theorem Data.commit_bytes (h : Data l b c m) (i : Fin 48) :
    m.read8 (l.commit.base + BitVec.ofNat 64 i.val) = (ByteArray.mk c.toArray)[i.val]!.toBitVec :=
  vectorEqual m l.commit.base i h.commitment

#print axioms Ready.alignment
#print axioms Ready.buffers
#print axioms Data.source_bytes
#print axioms Data.commit_bytes
end Crypto.Kzg.VerifyBlobKzgProofBatch.Hash
