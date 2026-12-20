import Proofs.KzgVerifyBlobKzgProofBatch.TranscriptFrame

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

def start (n i : Nat) := blobData n + (56 + 160 * i)
def pos (y : Bool) := if y then 80 else 48
def source (r : Region) (n i : Nat) (y : Bool) := (if y then Column.ys else Column.zs).cell r n i

structure Piece (r : Region) (o k : Nat) (m t : Arm64.Memory) (b : Vector UInt8 k) : Prop where
  writes : Writes r o k m t
  data : ByteSpan t (slot r o k).base ⟨b.toArray⟩

def Converted (r : Region) (n i : Nat) (y : Bool) (m t : Arm64.Memory) :=
  Piece r (start n i + pos y) 32 m t
    (FrToBytes.referenceBytes (readBytes m (source r n i y).base 32))

variable {r : Region} {m t u w f : Arm64.Memory} {cap n i o l k : Nat} {a : Batch}
    {v : Input} {x : Values} {cb pb : Bytes48}

theorem Piece.keep {b : Vector UInt8 k} (h : Piece r o k m t b)
    (ready : Ready r cap n) (g : Writes r (o+k) l t u) (room : 8+(o+k)+l ≤ r.bytes) :
    ByteSpan u (slot r o k).base ⟨b.toArray⟩ :=
  g.span ready room (d := o) (by change o+b.toArray.size ≤ o+k;rw [b.size_toArray]) h.data

theorem Converted.piece {y : Bool} (h : Converted r n i y m t) (data : Stored r n i m x) :
    Piece r (start n i + pos y) 32 m t (blsFieldToBytes (if y then x.y else x.z)) := by
  unfold Converted at h
  cases y
  · rw [show source r n i false = Column.zs.cell r n i from rfl,input data.z,serialized] at h
    exact h
  · rw [show source r n i true = Column.ys.cell r n i from rfl,input data.y,serialized] at h
    exact h

structure Turn (r : Region) (n i : Nat) (cb pb : Bytes48) (m f : Arm64.Memory) : Prop where
  stages : ∃ t u w,
    Piece r (start n i) 48 m t cb ∧ Converted r n i false t u ∧
    Converted r n i true u w ∧ Piece r (start n i + 112) 48 w f pb

theorem Turn.recorded (h : Turn r n i cb pb m f) (ready : Ready r cap n)
    (lt : i < n) (stored : Stored r n i m x) :
    Writes r (start n i) 160 m f ∧
    Record f (record r n i).base ((⟨cb⟩,x.z),(x.y,⟨pb⟩)) := by
  have space : 8+start n i+160 ≤ r.bytes := by
    have := ready.space
    unfold start blobData
    omega
  have after : 532480+352*n ≤ start n i := by unfold start blobData;omega
  obtain ⟨t,u,w,c,z,y,p⟩ := h.stages
  have beforeZ := stored.keep ready lt (c.writes.rows ready (by omega) after i lt)
  have z' := z.piece beforeZ
  have wz : Writes r (start n i+48) 32 t u := z'.writes
  have beforeY := beforeZ.keep ready lt (wz.rows ready (by omega) (by omega) i lt)
  have y' := y.piece beforeY
  have wy : Writes r (start n i+80) 32 u w := y'.writes
  have yp := wy.join p.writes ready.valid (by omega)
  have zyp := wz.join yp ready.valid (by omega)
  refine ⟨c.writes.join zyp ready.valid (by omega),c.keep ready zyp (by omega),?_,?_,?_⟩
  · rw [← show BitVec.ofNat 64 48 = 48#64 from rfl]
    unfold record
    rw [offset _ _ _ _ 32]
    exact z'.keep ready yp (by unfold pos;simp;omega)
  · rw [← show BitVec.ofNat 64 80 = 80#64 from rfl]
    unfold record
    rw [offset _ _ _ _ 32]
    exact y'.keep ready p.writes (by unfold pos;simp;omega)
  · rw [← show BitVec.ofNat 64 112 = 112#64 from rfl]
    unfold record
    rw [offset _ _ _ _ 48]
    exact p.data

structure Progress (v : Input) (r : Region) (m : Arm64.Memory) (a : Batch) (i : Nat) : Prop where
  rows : Rows v r m v.blobs.size a
  written : Written m r v.blobs.size i a

theorem Progress.step (h : Progress v r m a i) (ready : Ready r v.capacity v.blobs.size)
    (lt : i < v.blobs.size)
    (turn : Turn r v.blobs.size i (v.commitments[i]'(lt.trans_eq h.rows.commitments.symm))
      (v.proofs[i]'(lt.trans_eq h.rows.proofs.symm)) m f) :
    Progress v r f a (i+1) := by
  obtain ⟨x,atRow,stored⟩ := h.rows.memory i lt
  obtain ⟨writes,data⟩ := turn.recorded ready lt stored
  have room := ready.space
  refine ⟨h.rows.keep ready (writes.rows ready (by unfold start blobData;omega)
    (by unfold start blobData;omega)),(h.written.keep ready writes lt).advance lt ?_⟩
  rw [row_at h.rows.aligned lt atRow]
  exact data

#print axioms Piece.keep
#print axioms Converted.piece
#print axioms Turn.recorded
#print axioms Progress.step
end Crypto.Kzg.VerifyBlobKzgProofBatch.Transcript
