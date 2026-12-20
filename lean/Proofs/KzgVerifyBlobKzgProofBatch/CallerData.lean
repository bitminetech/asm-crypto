import Proofs.KzgVerifyBlobKzgProofBatch.CallerLayout
import Proofs.KzgVerifyBlobKzgProof.Inputs
import Proofs.KzgTrustedSetupOfBytes.Protection

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 2800000

namespace Crypto.Kzg.VerifyBlobKzgProofBatch
open Crypto.Baseline (Address Region)
open Crypto.BlsMillerLoop (Unchanged Within)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.ChaCha20 (readBytes)
open Crypto.HMACSHA256 (regionSlice regionSlice_inside regionSlice_valid)

namespace ListBuffer
def item (b : ListBuffer) (width count index : Nat) :=
  regionSlice (b.payload width count) (width * index) width

variable {b : ListBuffer} {width count i : Nat} {m n : Arm64.Memory}

theorem Valid.item (h : b.Valid width count) (lt : i < count) :
    (b.item width count i).Valid ∧ Within (b.item width count i) b.area := by
  have fits : width * i + width ≤ (b.payload width count).bytes :=
    Nat.mul_succ width i ▸ Nat.mul_le_mul_left width lt
  exact ⟨regionSlice_valid _ _ _ h.payload fits,
    fun q hit => h.inside q (regionSlice_inside _ _ _ h.payload fits q hit)⟩

theorem Valid.word (h : b.Valid width count) (same : Unchanged m n b.area)
    (off : Nat) (small : off + 8 ≤ 24) :
    n.read64 (b.area.base + BitVec.ofNat 64 off) = m.read64 (b.area.base + BitVec.ofNat 64 off) := by
  have fits := Nat.le_trans small (Nat.le_trans h.header (Nat.le_trans (Nat.le_add_right _ _) h.fits))
  exact BlsPairingCheck.keep_word
    (same.sub (regionSlice_inside _ off 8 h.valid fits)) (regionSlice_valid _ _ _ h.valid fits)

theorem Stored.keep (h : b.Stored count m) (v : b.Valid width count)
    (same : Unchanged m n b.area) : b.Stored count n := by
  have base : n.read64 b.area.base = m.read64 b.area.base := by simpa using v.word same 0 (by decide)
  exact ⟨(congrArg BitVec.toNat base).trans h.size,
    (congrArg BitVec.toNat (v.word same 8 (by decide))).trans h.offset,
    (congrArg BitVec.toNat (v.word same 16 (by decide))).trans h.countField⟩

#print axioms Valid.item
#print axioms Valid.word
#print axioms Stored.keep
end ListBuffer

namespace Caller

structure Contents (l : Layout) (v : Input) (m : Arm64.Memory) : Prop where
  origin : ∃ raw, TrustedSetupOfBytes.reference raw = .ok v.setup
  settings : TrustedSetupOfBytes.Settings l.settings m v.setup
  blobs : l.blobs.Stored v.blobs.size m
  commitments : l.commitments.Stored v.commitments.size m
  proofs : l.proofs.Stored v.proofs.size m
  blob : ∀ i (lt : i < v.blobs.size),
    readBytes m (l.blobs.item 131072 v.blobs.size i).base 131072 = v.blobs[i]
  key : ∀ i (lt : i < v.commitments.size),
    (readWords m (l.commitments.item 48 v.commitments.size i).base).bytes = v.commitments[i]
  proof : ∀ i (lt : i < v.proofs.size),
    (readWords m (l.proofs.item 48 v.proofs.size i).base).bytes = v.proofs[i]
  size : (m.read64 l.work).toNat = v.capacity

variable {l : Layout} {v : Input} {m n : Arm64.Memory}

theorem Valid.header_valid (h : Valid l v) : l.header.Valid := by
  simpa [regionSlice,Layout.scratch,Layout.header] using
    regionSlice_valid _ 0 8 h.storage (show 0 + 8 ≤ v.capacity by simpa using h.header)

theorem Contents.keep (h : Contents l v m) (valid : Valid l v)
    (same : ∀ i, Unchanged m n (l.source i)) (header : Unchanged m n l.header) : Contents l v n := by
  refine ⟨h.origin,h.settings.keep valid.settings (same .settings),
    h.blobs.keep valid.blobs (same .blobs),h.commitments.keep valid.commitments (same .commitments),
    h.proofs.keep valid.proofs (same .proofs),?_,?_,?_,
    (congrArg BitVec.toNat (BlsPairingCheck.keep_word header valid.header_valid)).trans h.size⟩
  · intro i lt
    obtain ⟨ok,inside⟩ := valid.blobs.item lt
    exact (VerifyBlobKzgProof.blob_keep ok ((same .blobs).sub inside)).trans (h.blob i lt)
  · intro i lt
    obtain ⟨ok,inside⟩ := valid.commitments.item lt
    exact (congrArg _ (BlsFp12Conjugate.words_agree n m ok ((same .commitments).sub inside))).trans
      (h.key i lt)
  · intro i lt
    obtain ⟨ok,inside⟩ := valid.proofs.item lt
    exact (congrArg _ (BlsFp12Conjugate.words_agree n m ok ((same .proofs).sub inside))).trans
      (h.proof i lt)

theorem Contents.row (h : Contents l v m) (ok : (l.buffers v).Valid v)
    {i : Nat} (lt : i < v.blobs.size) :
    let b := (l.buffers v).layout v i
    Hash.Data b v.blobs[i] (ok.key lt) m ∧
    (b.row.point b.commitments false).read m = ok.key lt ∧
    (b.row.point (l.buffers v).proofs true).read m = ok.proof lt := by
  have key := h.key i (lt.trans_eq ok.commitments.symm)
  have proof := h.proof i (lt.trans_eq ok.proofs.symm)
  exact ⟨⟨h.blob i lt,(BlsG1Uncompress.ARM64.read_word_bytes m _).symm.trans key⟩,key,proof⟩

#print axioms Valid.header_valid
#print axioms Contents.keep
#print axioms Contents.row
end Caller
end Crypto.Kzg.VerifyBlobKzgProofBatch
