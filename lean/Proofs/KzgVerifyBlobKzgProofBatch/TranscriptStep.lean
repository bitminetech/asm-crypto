import Proofs.KzgVerifyBlobKzgProofBatch.TranscriptCopy

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 2600000

namespace Crypto.Kzg.VerifyBlobKzgProofBatch.Transcript
open Crypto.Baseline (Address Region)
open Crypto.Kzg.BatchImages.Workspace (slot blobData Ready)
open Crypto.Kzg.CellChallenge (ByteSpan)
open Crypto.HMACSHA256 (EncodedByteList)
open Crypto.Kzg.FrInverse (encode encodeValue)
open Crypto.ChaCha20 (readBytes)
open EthLib.Base.ByteOrder (toLE_ofLE)
open EthLib.Cryptography.Kzg (Bytes48 blsFieldToBytes)
open EthLib.Cryptography.Bls (Fr)
open Challenge (Row appendRow header header_size message transcript)

variable {l : BlobRow} {m t u w f : Arm64.Memory} {v : Input} {a : Batch} {i : Nat} {r : Region}

theorem Turn.of_calls {keys signatures : Region}
    (key : Copied (l.point keys false) m t)
    (point : Converted l.scratch l.count l.index false t u)
    (value : Converted l.scratch l.count l.index true u w)
    (proof : Copied (l.point signatures true) w f) :
    Turn l.scratch l.count l.index ((l.point keys false).read m) ((l.point signatures true).read w) m f :=
  ⟨t,u,w,key,point,value,proof⟩

theorem cursor_next (r : Region) (n i : Nat) :
    (record r n i).base + 160#64 = (record r n (i+1)).base := by
  rw [← record_base,← record_base,BitVec.add_assoc]
  rw [show 56 + 160 * (i+1) = 56 + 160 * i + 160 by omega,BitVec.ofNat_add (56+160 * i) 160]

theorem proof_end (l : BlobRow) (signatures : Region) :
    (dest (l.point signatures true)).base + 48#64 =
      (record l.scratch l.count (l.index+1)).base := by
  rw [← dest_base,← cursor_next,BitVec.add_assoc]
  rfl

theorem cursor_done (r : Region) (n : Nat) :
    (record r n n).base = (digest r n).base := rfl

theorem Progress.keep (h : Progress v r m a i) (ready : Ready r v.capacity v.blobs.size)
    (same : ∀ p, r.Contains p → t.cells p = m.cells p) : Progress v r t a i := by
  let n := v.blobs.size
  have room : 8 + blobData n + (56+160*n) ≤ r.bytes := by
    have := ready.space
    unfold n blobData
    omega
  have full : (work r n).Valid := (ready.usable (blobData n) (56+160*n)
    (by unfold blobData;omega) room).valid
  have inside := (ready.usable (blobData n) (56+160*n) (by unfold blobData;omega) room).inside
  have word (k : Nat) (small : k ≤ 16) :
      t.read64 ((work r n).base + BitVec.ofNat 64 k) =
      m.read64 ((work r n).base + BitVec.ofNat 64 k) := by
    apply Crypto.HMACSHA256.ARM64.read64_eq_of_cells
    intro b
    rw [BitVec.add_assoc,← BitVec.ofNat_add]
    exact same _ (inside _ (Crypto.ARM64.Imported.caller_region_contains_offset _ full _
      (by change k+b.val < 56+160*n;omega)))
  have zero := word 0 (by decide)
  simp only [BitVec.add_zero] at zero
  have info := h.written.metadata
  refine ⟨h.rows.keep ready (fun j lt d p hit => same p ((Column.usable ready lt d).inside p hit)),
    h.written.aligned,h.written.bound,⟨zero.trans info.size,(word 8 (by decide)).trans info.offset,
      (word 16 (by decide)).trans info.count⟩,?_⟩
  intro j
  refine (Crypto.ARM64.Imported.read8_of_cell _ (same _ ?_)).trans (h.written.payload j)
  rw [BitVec.add_assoc,← show BitVec.ofNat 64 24 = 24#64 from rfl,← BitVec.ofNat_add]
  apply inside
  apply Crypto.ARM64.Imported.caller_region_contains_offset _ full
  change 24+j.val < 56+160*v.blobs.size
  have bound := Nat.lt_of_lt_of_eq j.isLt h.written.size
  have := h.written.bound
  omega

#print axioms Turn.of_calls
#print axioms cursor_next
#print axioms proof_end
#print axioms cursor_done
#print axioms Progress.keep
end Crypto.Kzg.VerifyBlobKzgProofBatch.Transcript
