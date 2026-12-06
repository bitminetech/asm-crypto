import Proofs.Reference
import Reference.KzgFrFromDigest
import EthLib.Cryptography.Kzg.Polynomials
import EthLib.Cryptography.Proofs.Bls.Fr

namespace Crypto.Kzg.CellChallenge

open Crypto.Kzg.FrSub (ScalarBytes modulus)
open EthLib.Base.ByteOrder (toBE toLE)
open EthLib.Cryptography.Bls (Fr)
open EthLib.Cryptography.Kzg (Bytes48 blsFieldToBytes)
open EthLib.Cryptography.Kzg.Constants

abbrev Evaluations := Vector Fr FIELD_ELEMENTS_PER_CELL
abbrev Cell := Vector UInt8 BYTES_PER_CELL

structure Entry where
  commitmentIndex : UInt64
  cellIndex : UInt64
  evaluations : Evaluations
  proof : Bytes48

def encodeCell (values : Evaluations) : Cell :=
  (values.map blsFieldToBytes).flatten

def eight (n : Nat) : ByteArray := ⟨(toBE 8 n).toArray⟩

def header (m n : Nat) : ByteArray :=
  RANDOM_CHALLENGE_KZG_CELL_BATCH_DOMAIN ++
    eight FIELD_ELEMENTS_PER_BLOB ++ eight FIELD_ELEMENTS_PER_CELL ++ eight m ++ eight n

def encodeEntry (entry : Entry) : ByteArray :=
  eight entry.commitmentIndex.toNat ++ eight entry.cellIndex.toNat ++
    ⟨(encodeCell entry.evaluations).toArray⟩ ++ ⟨entry.proof.toArray⟩

/-- EthLib's cell batch challenge transcript for the admitted equal-length
input arrays, pairing each index, canonical cell and proof before hashing. -/
def transcript (commitments : Array Bytes48) (entries : Array Entry) : ByteArray :=
  let withCommitments := commitments.toList.foldl (fun data c => data ++ ⟨c.toArray⟩) (header commitments.size entries.size)
  entries.toList.foldl (fun data entry => data ++ encodeEntry entry) withCommitments

def reference (commitments : Array Bytes48) (entries : Array Entry) : Fr :=
  Fr.hashToBlsField (transcript commitments entries)

def referenceBytes (commitments : Array Bytes48) (entries : Array Entry) : ScalarBytes :=
  toLE 32 ((reference commitments entries).val * 2 ^ 256 % modulus)

def inputExtent (m n : Nat) : Nat := 72 + 48 * m + 2112 * n
def workExtent (m n : Nat) : Nat := inputExtent m n + 32

def message (commitments : Array Bytes48) (entries : Array Entry) : Crypto.Reference.ByteList :=
  ⟨inputExtent commitments.size entries.size, 24, transcript commitments entries⟩

private theorem fold_width {α : Type} (encode : α → ByteArray) (width : Nat)
    (sized : ∀ x, (encode x).size = width) (rows : List α) (initial : ByteArray) :
    (rows.foldl (fun acc x => acc ++ encode x) initial).size = initial.size + width * rows.length := by
  induction rows generalizing initial with
  | nil => simp
  | cons row tail ih =>
    simp only [List.foldl_cons, ih, ByteArray.size_append, sized, List.length_cons, Nat.mul_succ]
    omega

theorem header_size (m n : Nat) : (header m n).size = 48 := by
  have domain : RANDOM_CHALLENGE_KZG_CELL_BATCH_DOMAIN.size = 16 := by decide +kernel
  have sized (k : Nat) : (eight k).size = 8 := by simp [eight, ByteArray.size]
  simp only [header, ByteArray.size_append, domain, sized]

theorem encodeEntry_size (entry : Entry) : (encodeEntry entry).size = 2112 := by
  simp [encodeEntry, eight, ByteArray.size_append, ByteArray.size, BYTES_PER_CELL, FIELD_ELEMENTS_PER_CELL,
    BYTES_PER_FIELD_ELEMENT]

theorem message_size (commitments : Array Bytes48) (entries : Array Entry) :
    (message commitments entries).bytes.size = 48 + 48 * commitments.size + 2112 * entries.size := by
  have commitment_width (bytes : Bytes48) : (⟨bytes.toArray⟩ : ByteArray).size = 48 := by
    simp [ByteArray.size]
  unfold message transcript
  rw [fold_width encodeEntry 2112 encodeEntry_size]
  rw [fold_width (fun bytes : Bytes48 => ⟨bytes.toArray⟩) 48 commitment_width]
  simp [header_size]

theorem message_fits (commitments : Array Bytes48) (entries : Array Entry) :
    (message commitments entries).WellFormed := by
  have bytes := message_size commitments entries
  change 24 ≤ 24 ∧ 24 % 8 = 0 ∧ 24 ≤ inputExtent commitments.size entries.size ∧
    _ ≤ inputExtent commitments.size entries.size - 24
  exact ⟨by decide, by decide, by unfold inputExtent; omega, by unfold inputExtent; omega⟩

theorem digest_call_result (commitments : Array Bytes48) (entries : Array Entry)
    (bound : (transcript commitments entries).size < 2 ^ 61) :
    Crypto.Kzg.FrFromDigest.referenceBytes (Crypto.Reference.sha256 (message commitments entries)).2 =
      referenceBytes commitments entries := by
  let payload := transcript commitments entries
  have digest :
      (Crypto.Reference.sha256 (message commitments entries)).2 =
        EthLib.Cryptography.Hash.Sha256.hash32 payload := by
    change (if 2 ^ 61 ≤ payload.size then _ else _) = _
    exact if_neg (Nat.not_le.mpr bound)
  have hashBytes :
      (EthLib.Cryptography.Hash.Sha256.hash32 payload).toList =
        (EthLib.Cryptography.Hash.sha256 payload).data.toList := rfl
  rw [digest]
  unfold Crypto.Kzg.FrFromDigest.referenceBytes Crypto.Kzg.FrFromDigest.referenceValue
    Crypto.Kzg.FrFromDigest.digestValue referenceBytes reference Fr.hashToBlsField
  rw [hashBytes, Fr.val_ofNat]
  have modulusEq : Fr.modulus = modulus := rfl
  rw [modulusEq, Nat.mod_mul_mod]

end Crypto.Kzg.CellChallenge
