import Proofs.KzgVerifyCellKzgProofBatch.Transcript
import Proofs.KzgCellChallenge.Request
import Proofs.BlsG2Compress.OutputMemory

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 3200000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.Transcript
open EthLib.Cryptography.Kzg (KZGCommitment KZGProof CosetEvals)
open Crypto.Reference.KzgCellIndices (indexValue)
open CellChallenge (Entry Inputs EncodedRequest RequestLayout encodeCell)
open Table (Prefix)
open Crypto.BlsG2Compress (byte_of_readWords)
open Crypto.HMACSHA256 (regionSlice)
open VerifyBlobKzgProofBatch (ListBuffer)
open BatchImages.IndexCheck (data)

def args (p : Prefix) (es : Array Entry) : Inputs := ⟨p.keys.map KZGCommitment.bytes,es⟩

def layout (l : Layout) (v : Input) (p : Prefix) (es : Array Entry) : (args p es).Layout where
  base := l.work + 8 + 274472
  table := (Columns.area l v 0).base
  pointers := Vector.ofFn (fun i => (Table.source l v (p.origin i.val)).base)
  commitmentIndices := (Columns.area l v 1).base
  cellIndices := data l.indices (.cell v)
  cells := (l.cells.payload 2048 v.cells.size).base
  proofs := (l.proofs.payload 48 v.proofs.size).base

variable {l : Layout} {v : Input} {p : Prefix} {ys : Array CosetEvals} {ps : Array KZGProof}
  {es : Array Entry} {m : Arm64.Memory}

def Header (l : Layout) (v : Input) (p : Prefix) (es : Array Entry) (m : Arm64.Memory) :=
  ∀ i : Fin 7, m.read64 ((layout l v p es).base + BitVec.ofNat 64 (8 * i.val)) =
    (layout l v p es).header[i]

private theorem project {α β : Type} {a : Array α} {b : Array β} {f : α → β}
    (eq : a.map f = b) (i : Fin a.size) :
    ∃ hi : i.val < b.size, b[i.val] = f a[i.val] := by
  subst b
  exact ⟨by simp,Array.getElem_map ..⟩

private theorem readByte (m : Arm64.Memory) (a : Crypto.Baseline.Address) (n : Nat) (j : Fin n) :
    (Crypto.ChaCha20.readBytes m a n)[j.val].toBitVec =
      m.read8 (a + BitVec.ofNat 64 j.val) := by
  simp only [Crypto.ChaCha20.readBytes,Vector.getElem_ofFn]

theorem pointer (i : Fin (args p es).commitments.size) :
    (layout l v p es).pointers[i] = (Table.source l v (p.origin i.val)).base := by
  change (layout l v p es).pointers[i.val] = _
  simp only [layout,Vector.getElem_ofFn]

theorem Content.encoded (h : Content v p ys ps es) (raw : l.Contents v m)
    (stored : Table.Stored l v p m) (header : Header l v p es m) :
    EncodedRequest m (args p es) (layout l v p es) := by
  refine ⟨header,?_,?_,?_,?_,?_,?_⟩
  · intro i
    rw [pointer]
    exact stored.pointers _ (by simpa [args] using i.isLt)
  · intro i j
    have hi : i.val < p.keys.size := by simpa [args] using i.isLt
    obtain ⟨_,lt,src⟩ := stored.valid.source i.val hi
    have key := (raw.key _ lt).trans src
    have b := byte_of_readWords m (Table.source l v (p.origin i.val)).base j
    unfold Table.source at b
    rw [key] at b
    rw [pointer]
    change _ = ((p.keys.map KZGCommitment.bytes)[i.val])[j.val].toBitVec
    rw [Array.getElem_map, b]
    rfl
  · intro i
    obtain ⟨lt,eq⟩ := project h.places i
    have read := stored.places _ lt
    rw [eq] at read
    exact read
  · intro i
    obtain ⟨lt,eq⟩ := project h.indices i
    have hi : i.val < v.indices.length := by simpa using lt
    have read := raw.data.indicesStored.words ⟨i.val,hi⟩
    simp only [List.getElem_toArray,List.getElem_map] at eq
    change (m.read64 (data l.indices (.cell v) + BitVec.ofNat 64 (8 * i.val))).toNat =
      indexValue v.indices[i.val] at read
    rw [eq] at read
    simpa only [BitVec.ofNat_toNat,BitVec.setWidth_eq] using congrArg (BitVec.ofNat 64) read
  · intro i j
    obtain ⟨lt,eq⟩ := project h.packed.cells i
    have read := raw.data.rows i.val lt
    change v.cells[i.val] = encodeCell es[i.val].evaluations at eq
    change Crypto.ChaCha20.readBytes m (l.cells.item 2048 v.cells.size i.val).base 2048 =
      v.cells[i.val] at read
    rw [eq] at read
    change _ = (encodeCell es[i.val].evaluations)[j.val].toBitVec
    have b := readByte m (l.cells.item 2048 v.cells.size i.val).base 2048 j
    rw [read] at b
    refine Eq.trans ?_ b.symm
    simp only [layout,ListBuffer.item,regionSlice,BitVec.ofNat_add,BitVec.add_assoc]
  · intro i j
    obtain ⟨lt,eq⟩ := project h.packed.proofs i
    have read := raw.proof i.val lt
    change v.proofs[i.val] = es[i.val].proof at eq
    rw [eq] at read
    change _ = es[i.val].proof[j.val].toBitVec
    rw [← read,byte_of_readWords _ _ j]
    simp only [layout,ListBuffer.item,regionSlice,BitVec.ofNat_add,BitVec.add_assoc]

#print axioms pointer
#print axioms Content.encoded
end Crypto.Kzg.VerifyCellKzgProofBatch.Transcript
