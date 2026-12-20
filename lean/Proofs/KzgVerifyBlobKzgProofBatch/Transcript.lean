import Proofs.KzgVerifyBlobKzgProofBatch.ValidationInput
import Proofs.KzgVerifyBlobKzgProofBatch.Scalars
import Proofs.KzgCellChallenge.WorkspaceEncoding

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

def work (r : Region) (n : Nat) := slot r (blobData n) (56 + 160*n)
def digest (r : Region) (n : Nat) := slot r (blobData n + (56 + 160*n)) 32
def record (r : Region) (n i : Nat) := slot r (blobData n + (56 + 160 * i)) 160
def scalar (r : Region) (n i : Nat) (y : Bool) :=
  slot r (blobData n + (56 + 160 * i) + if y then 80 else 48) 32
def rowsOf (a : Batch) : List Row :=
  ((a.1.zip a.2.2.1).zip (a.2.2.2.1.zip a.2.2.2.2.1)).toList
def request (a : Batch) := message a.1 a.2.2.1 a.2.2.2.1 a.2.2.2.2.1

variable {m t : Arm64.Memory} {r : Region} {i n cap : Nat} {a : Batch} {v : Input}

theorem record_base (r : Region) (n i : Nat) :
    (work r n).base + BitVec.ofNat 64 (56 + 160 * i) = (record r n i).base := by
  change r.base + BitVec.ofNat 64 (8 + blobData n) + _ =
    r.base + BitVec.ofNat 64 (8 + (blobData n + (56 + 160 * i)))
  rw [BitVec.add_assoc,← BitVec.ofNat_add,Nat.add_assoc 8]

theorem scalar_base (r : Region) (n i : Nat) (y : Bool) :
    (record r n i).base + (if y then 80#64 else 48#64) = (scalar r n i y).base := by
  change r.base + BitVec.ofNat 64 (8 + (blobData n + (56 + 160 * i))) + _ =
    r.base + BitVec.ofNat 64 (8 + (blobData n + (56 + 160 * i) + if y then 80 else 48))
  cases y <;> simp only [BitVec.ofNat_add,BitVec.add_assoc,if_true,Bool.false_eq_true,if_false]

theorem rows_length (h : Aligned n a) : (rowsOf a).length = n := by
  rcases a with ⟨cs,cg,zs,ys,ps,pg⟩
  obtain ⟨e,_,f,g,j,_⟩ := h
  simp [rowsOf,e,f,g,j]

theorem row_at {x : Values} {cb pb : Bytes48} (h : Aligned n a) (lt : i < n)
    (entry : x.atIndex cb pb i a) :
    (rowsOf a)[i]'(by rwa [rows_length h]) = ((⟨cb⟩,x.z),(x.y,⟨pb⟩)) := by
  rcases a with ⟨cs,cg,zs,ys,ps,pg⟩
  obtain ⟨e,_,f,g,j,_⟩ := h
  simp only [Values.atIndex] at entry
  obtain ⟨c,_,z,y,p,_⟩ := entry
  simp only [rowsOf,Array.getElem_toList,Array.getElem_zip]
  rw [(Array.getElem?_eq_some_iff.mp c).choose_spec,(Array.getElem?_eq_some_iff.mp z).choose_spec,
    (Array.getElem?_eq_some_iff.mp y).choose_spec,(Array.getElem?_eq_some_iff.mp p).choose_spec]

theorem input {addr : Address} {x : Fr} (stored : BatchInverse.residue m addr = encodeValue x) :
    readBytes m addr 32 = encode x := by
  rw [QuotientInDomain.read_scalar] at stored
  rw [encode,← stored,toLE_ofLE]

structure Record (m : Arm64.Memory) (p : Address) (item : Row) : Prop where
  key : ByteSpan m p ⟨item.1.1.bytes.toArray⟩
  point : ByteSpan m (p+48#64) ⟨(blsFieldToBytes item.1.2).toArray⟩
  value : ByteSpan m (p+80#64) ⟨(blsFieldToBytes item.2.1).toArray⟩
  proof : ByteSpan m (p+112#64) ⟨item.2.2.bytes.toArray⟩

theorem Record.append {p : Address} {bytes : ByteArray} {row : Row}
    (earlier : ByteSpan m p bytes)
    (current : Record m (p + BitVec.ofNat 64 bytes.size) row) :
    ByteSpan m p (appendRow bytes row) := by
  rcases row with ⟨⟨c,z⟩,⟨y,b⟩⟩
  have size {k : Nat} (v : Vector UInt8 k) : (⟨v.toArray⟩ : ByteArray).size = k := v.size_toArray
  unfold appendRow
  refine (((earlier.append current.key).append ?_).append ?_).append ?_
  · simpa only [ByteArray.size_append,size,BitVec.ofNat_add,← BitVec.add_assoc] using current.point
  · simp only [ByteArray.size_append,size,BitVec.ofNat_add,← BitVec.add_assoc]
    rw [BitVec.add_assoc _ (BitVec.ofNat 64 48)]
    exact current.value
  · simp only [ByteArray.size_append,size,BitVec.ofNat_add,← BitVec.add_assoc]
    rw [BitVec.add_assoc _ (BitVec.ofNat 64 48),BitVec.add_assoc _ (BitVec.ofNat 64 48 + _)]
    exact current.proof

#print axioms record_base
#print axioms scalar_base
#print axioms rows_length
#print axioms row_at
#print axioms input
#print axioms Record.append
end Crypto.Kzg.VerifyBlobKzgProofBatch.Transcript
