import Proofs.KzgVerifyBlobKzgProofBatch.TranscriptFrame
import Proofs.KzgFrFromDigest.Encoding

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

open Crypto.Kzg.BatchImages.Workspace (Usable)
open Crypto.Kzg.FrFromDigest (digestAt referenceBytes)
open EthLib.Base.ByteOrder (toLE)
open EthLib.Cryptography.Kzg (computeVerifyKzgProofBatchChallenge)

def randomSlot (r : Region) := slot r 524288 32
def randomValue (a : Batch) :=
  computeVerifyKzgProofBatchChallenge a.1 a.2.2.1 a.2.2.2.1 a.2.2.2.2.1

structure Message (r : Region) (n : Nat) (a : Batch) : Prop where
  extent : (request a).size = (work r n).bytes
  fits : (request a).WellFormed
  bytes : (request a).bytes.size = 32 + 160*n
  limit : (request a).bytes.size < 2^61
  small : (request a).size < 2^64
  data : Usable r (blobData n) (56 + 160*n)
  hash : Usable r (blobData n + (56 + 160*n)) 32
  field : Usable r 524288 32
  separate : (work r n).Disjoint (digest r n)
  nonoverlap : (randomSlot r).Disjoint (digest r n)
  result : referenceBytes (Crypto.Reference.sha256 (request a)).2 = encode (randomValue a)

variable {m t u : Arm64.Memory} {r : Region} {n cap : Nat} {a : Batch} {v : Input}

theorem layout (ready : Ready r cap n) (h : Aligned n a) (extent : 24 + 131072*n < 2^64) :
    Message r n a := by
  rcases a with ⟨cs,cg,zs,ys,ps,pg⟩
  obtain ⟨sz,_,z,y,p,_⟩ := h
  subst n
  have size := Challenge.message_size cs zs ys ps z y p
  obtain ⟨data,hash,separate,_⟩ := Challenge.buffers cs zs ys ps ready
  have room := ready.space
  exact ⟨rfl,Challenge.message_fits cs zs ys ps z y p,size,
    by change (message cs zs ys ps).bytes.size < _; rw [size]; omega,
    by change 56+160*cs.size < _; omega,data,hash,ready.usable _ _ (by decide) (by omega),
    separate,ready.separate (by unfold blobData; omega) (by unfold blobData; omega),
    Challenge.digest_call_result cs zs ys ps z y p extent⟩

theorem random_base (r : Region) :
    r.base + 8#64 + 524288#64 = (randomSlot r).base := by
  rw [BitVec.add_assoc]
  rfl

theorem digest_base (r : Region) (n : Nat) :
    (work r n).base + BitVec.ofNat 64 (56 + 160*n) = (digest r n).base := record_base r n n

theorem hash_keep (ready : Ready r v.capacity v.blobs.size)
    (rows : Rows v r m v.blobs.size a)
    (changes : Writes r (blobData v.blobs.size + (56 + 160*v.blobs.size)) 32 m t) :
    Rows v r t v.blobs.size a := by
  have := ready.space
  exact rows.keep ready (changes.rows ready (by unfold blobData; omega) (by unfold blobData; omega))

theorem field_keep (ready : Ready r cap n) (changes : Writes r 524288 32 t u) :
    Preserves r n n t u := by
  intro j lt col q hit
  have := ready.space
  refine changes q ((Column.usable ready lt col).inside q hit) (fun bad => ?_)
  apply ready.separate (a := 524288) (al := 32)
    (b := col.start n + col.width*j) (bl := col.width) _ _ q ⟨bad,hit⟩
  all_goals cases col <;> simp only [Column.start,Column.width] <;> omega

structure Randomized (v : Input) (r : Region) (u : Arm64.Memory) (a : Batch) : Prop where
  rows : Rows v r u v.blobs.size a
  value : BatchInverse.residue u (randomSlot r).base = encodeValue (randomValue a)

theorem finish (ready : Ready r v.capacity v.blobs.size)
    (rows : Rows v r t v.blobs.size a) (msg : Message r v.blobs.size a)
    (hash : digestAt t (digest r v.blobs.size).base = (Crypto.Reference.sha256 (request a)).2)
    (changes : Writes r 524288 32 t u)
    (output : toLE 32 (BatchInverse.residue u (randomSlot r).base) =
      referenceBytes (digestAt t (digest r v.blobs.size).base)) :
    Randomized v r u a := by
  refine ⟨rows.keep ready (field_keep ready changes),?_⟩
  rw [hash,msg.result,QuotientInDomain.read_scalar,toLE_ofLE] at output
  rw [QuotientInDomain.read_scalar,output,read_encode]

#print axioms layout
#print axioms random_base
#print axioms digest_base
#print axioms hash_keep
#print axioms field_keep
#print axioms finish
end Crypto.Kzg.VerifyBlobKzgProofBatch.Transcript
