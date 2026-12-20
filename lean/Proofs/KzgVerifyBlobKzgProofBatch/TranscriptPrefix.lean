import Proofs.KzgVerifyBlobKzgProofBatch.Transcript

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

def partialBytes (n i : Nat) (a : Batch) :=
  ((rowsOf a).take i).foldl appendRow (header n)

structure Metadata (m : Arm64.Memory) (p : Address) (n : Nat) : Prop where
  size : m.read64 p = BitVec.ofNat 64 (56+160*n)
  offset : m.read64 (p+8#64) = 24#64
  count : m.read64 (p+16#64) = BitVec.ofNat 64 (32+160*n)

structure Written (m : Arm64.Memory) (r : Region) (n i : Nat) (a : Batch) : Prop where
  aligned : Aligned n a
  bound : i ≤ n
  metadata : Metadata m (work r n).base n
  payload : ByteSpan m ((work r n).base + 24#64) (partialBytes n i a)

variable {m t : Arm64.Memory} {r : Region} {i n cap : Nat} {a : Batch} {v : Input}

theorem Written.start (h : Aligned n a) (metadata : Metadata m (work r n).base n)
    (data : ByteSpan m ((work r n).base + 24#64) (header n)) :
    Written m r n 0 a := ⟨h,Nat.zero_le _,metadata,by simpa [partialBytes]⟩

theorem Written.size (h : Written m r n i a) :
    (partialBytes n i a).size = 32 + 160 * i := by
  rw [partialBytes,Challenge.fold_size,header_size,List.length_take,rows_length h.aligned,
    Nat.min_eq_left h.bound]

theorem Written.advance (h : Written m r n i a) (lt : i < n)
    (next : Record m (record r n i).base ((rowsOf a)[i]'(by rwa [rows_length h.aligned]))) :
    Written m r n (i+1) a := by
  refine ⟨h.aligned,lt,h.metadata,?_⟩
  have ok : i < (rowsOf a).length := by rwa [rows_length h.aligned]
  rw [partialBytes,List.take_add_one,List.getElem?_eq_getElem ok]
  simp only [Option.toList_some,List.foldl_append,List.foldl_cons,List.foldl_nil]
  apply Record.append h.payload
  rw [h.size,BitVec.add_assoc,← show BitVec.ofNat 64 24 = 24#64 from rfl,← BitVec.ofNat_add,
    show 24 + (32 + 160 * i) = 56 + 160 * i by omega,record_base]
  exact next

theorem Written.complete (h : Written m r n n a) :
    EncodedByteList m (work r n).base (request a) := by
  have same : partialBytes n n a = (request a).bytes := by
    have size : a.1.size = n := h.aligned.1
    unfold partialBytes
    rw [List.take_of_length_le (rows_length h.aligned).le]
    change _ = transcript a.1 a.2.2.1 a.2.2.2.1 a.2.2.2.2.1
    rw [transcript,← Array.foldl_toList,size]
    rfl
  have bytes := h.payload
  rw [same] at bytes
  refine ⟨?_,h.metadata.offset,?_,?_⟩
  · change _ = BitVec.ofNat 64 (56 + 160*a.1.size)
    rw [show a.1.size = n from h.aligned.1]
    exact h.metadata.size
  · rw [← same,h.size]
    exact h.metadata.count
  · intro j
    simpa only [BitVec.add_assoc,← show BitVec.ofNat 64 24 = 24#64 from rfl,
      ← BitVec.ofNat_add,request,message] using bytes j

theorem Written.digest (h : Written m r n n a) (extent : 24 + 131072*n < 2^64) :
    FrFromDigest.referenceBytes (Crypto.Reference.sha256 (request a)).2 =
      encode (EthLib.Cryptography.Kzg.computeVerifyKzgProofBatchChallenge
        a.1 a.2.2.1 a.2.2.2.1 a.2.2.2.2.1) := by
  rcases a with ⟨cs,cg,zs,ys,ps,pg⟩
  obtain ⟨sz,_,z,y,p,_⟩ := h.aligned
  exact Challenge.digest_call_result cs zs ys ps (z.trans sz.symm) (y.trans sz.symm)
    (p.trans sz.symm) (by rwa [sz])

#print axioms Written.start
#print axioms Written.size
#print axioms Written.advance
#print axioms Written.complete
#print axioms Written.digest
end Crypto.Kzg.VerifyBlobKzgProofBatch.Transcript
