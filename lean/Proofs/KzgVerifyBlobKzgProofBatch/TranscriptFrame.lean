import Proofs.KzgVerifyBlobKzgProofBatch.TranscriptPrefix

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

open Crypto.ARM64.Imported (caller_region_contains_offset read8_of_cell)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells)
open Crypto.HMACSHA256 (regionSlice_valid regionSlice_inside regionSlice_subset)
open Crypto.Kzg.BatchImages.Workspace (Usable)

def Writes (r : Region) (o l : Nat) (m t : Arm64.Memory) :=
  ∀ p, r.Contains p → ¬(slot r o l).Contains p → t.cells p = m.cells p

variable {r : Region} {m t u : Arm64.Memory} {cap n i o l k d : Nat} {a : Batch}

theorem Writes.join (h : Writes r o l m t) (g : Writes r (o+l) k t u)
    (valid : r.Valid) (room : 8+o+(l+k) ≤ r.bytes) : Writes r o (l+k) m u := by
  intro p hit away
  exact (g p hit (fun mem => away (regionSlice_subset r (8+(o+l)) k (8+o) (l+k)
    valid (by omega) (by omega) room p mem))).trans
    (h p hit (fun mem => away (regionSlice_subset r (8+o) l (8+o) (l+k)
      valid (by omega) (by omega) room p mem)))

theorem Writes.before (h : Writes r o l m t) (ready : Ready r cap n)
    (room : 8+o+l ≤ r.bytes) (order : d+k ≤ o) (p : Address) (hit : (slot r d k).Contains p) :
    t.cells p = m.cells p :=
  h p (regionSlice_inside _ _ _ ready.valid (by omega) _ hit)
    (fun mem => ready.separate order room p ⟨hit,mem⟩)

theorem Writes.rows (h : Writes r o l m t) (ready : Ready r cap n)
    (room : 8+o+l ≤ r.bytes) (order : 532480+352*n ≤ o) : Preserves r n n m t := by
  intro j lt col
  apply h.before ready room
  cases col <;> simp only [Column.start,Column.width] <;> omega

theorem Writes.span (h : Writes r o l m t) (ready : Ready r cap n)
    (room : 8+o+l ≤ r.bytes) {bytes : ByteArray} (order : d+bytes.size ≤ o)
    (data : ByteSpan m (slot r d bytes.size).base bytes) :
    ByteSpan t (slot r d bytes.size).base bytes := by
  have valid : (slot r d bytes.size).Valid := regionSlice_valid _ _ _ ready.valid (by omega)
  intro j
  exact (read8_of_cell _ (h.before ready room order _ (caller_region_contains_offset _
    valid j.val j.isLt))).trans (data j)

theorem offset (r : Region) (o l d k : Nat) :
    (slot r o l).base + BitVec.ofNat 64 d = (slot r (o+d) k).base := by
  change r.base + BitVec.ofNat 64 (8+o) + _ = r.base + BitVec.ofNat 64 (8+(o+d))
  rw [BitVec.add_assoc,← BitVec.ofNat_add,Nat.add_assoc]

theorem Written.keep (h : Written m r n i a) (ready : Ready r cap n)
    (same : Writes r (blobData n + (56+160 * i)) 160 m t) (lt : i < n) :
    Written t r n i a := by
  have room : 8 + (blobData n + (56+160 * i)) + 160 ≤ r.bytes := by
    have := ready.space
    unfold blobData
    omega
  have word (j : Nat) (small : j ≤ 16) :
      t.read64 ((work r n).base + BitVec.ofNat 64 j) =
      m.read64 ((work r n).base + BitVec.ofNat 64 j) := by
    unfold work
    rw [offset _ _ _ _ 8]
    apply read64_eq_of_cells
    intro b
    have valid : (slot r (blobData n+j) 8).Valid := regionSlice_valid _ _ _ ready.valid (by omega)
    exact same.before ready room (d := blobData n+j) (k := 8) (by omega) _
      (caller_region_contains_offset _ valid _ b.isLt)
  have zero := word 0 (by decide)
  simp only [BitVec.add_zero] at zero
  refine ⟨h.aligned,h.bound,⟨zero.trans h.metadata.size,(word 8 (by decide)).trans h.metadata.offset,
    (word 16 (by decide)).trans h.metadata.count⟩,?_⟩
  have data := h.payload
  unfold work at data ⊢
  rw [← show BitVec.ofNat 64 24 = 24#64 from rfl,offset _ _ _ _ (partialBytes n i a).size] at data ⊢
  exact same.span ready room (by rw [h.size];omega) data

theorem read_span {p : Address} {b : Vector UInt8 k} (data : readBytes m p k = b) :
    ByteSpan m p ⟨b.toArray⟩ := by
  subst b
  intro j
  rw [getElem!_pos _ j.val j.isLt]
  change _ = ((readBytes m p k).toArray[j.val]'j.isLt).toBitVec
  simp only [readBytes,Vector.toArray_ofFn,Array.getElem_ofFn]

#print axioms Writes.join
#print axioms Writes.before
#print axioms Writes.rows
#print axioms Writes.span
#print axioms offset
#print axioms Written.keep
#print axioms read_span
end Crypto.Kzg.VerifyBlobKzgProofBatch.Transcript
