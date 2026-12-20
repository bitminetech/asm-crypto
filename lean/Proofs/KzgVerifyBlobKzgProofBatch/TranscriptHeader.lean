import Proofs.KzgVerifyBlobKzgProofBatch.TranscriptStep
import Proofs.KzgCellChallenge.Endian
import Mathlib.Tactic.IntervalCases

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

open Crypto.Kzg.CellChallenge (eight word_big_endian)
open Crypto.HMACSHA256.ARM64 (writeWords writeWords_word writeWords_byte writeWords_outside)
open Crypto.ARM64.Imported (caller_outside_delta)
open EthLib.Cryptography.Kzg.Constants

def domain0 := 0x544142475a4b4352#64
def domain1 := 0x5f31565f5f5f4843#64
def elements := 0x10000000000000#64

def words (n : Address) : Nat → Address
  | 0 => 160#64 * n + 56#64
  | 1 => 24#64
  | 2 => 160#64 * n + 32#64
  | 3 => domain0
  | 4 => domain1
  | 5 => elements
  | _ => Arm64.rev64 n

def init (m : Arm64.Memory) (base n : Address) := writeWords m base (words n) 7
def fixed : ByteArray := RANDOM_CHALLENGE_KZG_BATCH_DOMAIN ++ eight FIELD_ELEMENTS_PER_BLOB

theorem fixed_size : fixed.size = 24 := by decide +kernel

theorem fixed_byte (n : Address) (i : Fin 24) :
    (words n (3 + i.val/8)).extractLsb' (8 * (i.val%8)) 8 = fixed[i.val]!.toBitVec := by
  have bytes : ∀ i : Fin 24,
      (words 0 (3 + i.val/8)).extractLsb' (8 * (i.val%8)) 8 = fixed[i.val]!.toBitVec :=
    by decide +kernel
  have eq : words n (3 + i.val/8) = words 0 (3 + i.val/8) := by
    have lt : i.val/8 < 3 := by have := i.isLt;omega
    generalize i.val/8 = j at lt ⊢
    interval_cases j <;> rfl
  rw [eq]
  exact bytes i

theorem payload (m : Arm64.Memory) (base n : Address) :
    ByteSpan (init m base n) (base + 24#64) (header n.toNat) := by
  have first : ByteSpan (init m base n) (base+24#64) fixed := by
    intro i
    have small : i.val < 24 := Nat.lt_of_lt_of_eq i.isLt fixed_size
    let k : Fin 8 := ⟨i.val%8,Nat.mod_lt _ (by decide)⟩
    have b := writeWords_byte m base (words n) 7 (3 + i.val/8) k (by omega) (by decide)
    rw [BitVec.add_assoc,← BitVec.ofNat_add,
      show 8*(3 + i.val/8)+k.val = 24 + i.val by dsimp [k];omega,
      BitVec.ofNat_add 24 i.val,← BitVec.add_assoc] at b
    exact b.trans (fixed_byte n ⟨i.val,small⟩)
  change ByteSpan _ _ (fixed ++ eight n.toNat)
  apply first.append
  rw [fixed_size,BitVec.add_assoc]
  intro i
  have small : i.val < 8 := by simpa [eight,ByteArray.size] using i.isLt
  have b := writeWords_byte m base (words n) 7 6 ⟨i.val,small⟩ (by decide) (by decide)
  rw [show words n 6 = Arm64.rev64 n from rfl,word_big_endian] at b
  rw [getElem!_pos (eight n.toNat) i.val i.isLt]
  exact b

theorem metadata (m : Arm64.Memory) (base : Address) (n : Nat) :
    Metadata (init m base (BitVec.ofNat 64 n)) base n := by
  have value (k : Nat) (lt : k < 7) :=
    writeWords_word m base (words (BitVec.ofNat 64 n)) 7 k lt (by decide)
  have zero := value 0 (by decide)
  simp only [Nat.mul_zero,BitVec.add_zero] at zero
  refine ⟨zero.trans ?_,value 1 (by decide),(value 2 (by decide)).trans ?_⟩
  all_goals rw [words,BitVec.add_comm,BitVec.ofNat_add,BitVec.ofNat_mul]

theorem begin_loop {m : Arm64.Memory} {v : Input} {r : Region} {a : Batch}
    (ready : Ready r v.capacity v.blobs.size) (rows : Rows v r m v.blobs.size a) :
    Progress v r (init m (work r v.blobs.size).base (BitVec.ofNat 64 v.blobs.size)) a 0 := by
  have space := ready.space
  have sz := ready.valid
  unfold Region.Valid at sz
  have bound : v.blobs.size < 2^64 := by omega
  have fit : 8+blobData v.blobs.size+56 ≤ r.bytes := by unfold blobData;omega
  have range := ready.usable (blobData v.blobs.size) 56 (by unfold blobData;omega) fit
  have changeOnly : Writes r (blobData v.blobs.size) 56 m
      (init m (work r v.blobs.size).base (BitVec.ofNat 64 v.blobs.size)) :=
    fun p _ away => writeWords_outside _ _ _ _ _ (caller_outside_delta _ range.valid p away)
  refine ⟨rows.keep ready (changeOnly.rows ready fit (by unfold blobData;omega)),
    Written.start rows.aligned (metadata _ _ _) ?_⟩
  have data := payload m (work r v.blobs.size).base (BitVec.ofNat 64 v.blobs.size)
  rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt bound] at data
  exact data

#print axioms fixed_size
#print axioms fixed_byte
#print axioms payload
#print axioms metadata
#print axioms begin_loop
end Crypto.Kzg.VerifyBlobKzgProofBatch.Transcript
