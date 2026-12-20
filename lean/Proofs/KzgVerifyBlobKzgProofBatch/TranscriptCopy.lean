import Proofs.KzgVerifyBlobKzgProofBatch.TranscriptRow
import Proofs.BlsG1Uncompress.ARMBytes

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 360000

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
open Crypto.ARM64.Imported (caller_region_contains_offset caller_outside_delta)
open Crypto.HMACSHA256.ARM64 (writeWords writeWords_outside writeWords_byte read64_byte)
open Crypto.BlsG1Uncompress.ARM64 (read_word_bytes)

def copyOffset (r : PointRow) := start r.count r.index + if r.proof then 112 else 0
def dest (r : PointRow) := slot r.scratch (copyOffset r) 48

variable {r : PointRow} {m t : Arm64.Memory}

theorem dest_base (r : PointRow) :
    (record r.scratch r.count r.index).base + (if r.proof then 112#64 else 0#64) = (dest r).base := by
  unfold record dest copyOffset start
  rw [← offset _ _ _ _ 48]
  cases r.proof <;> rfl

theorem usable (h : r.Valid) : Usable r.scratch (copyOffset r) 48 := by
  have := h.ready.space
  have := h.range
  apply h.ready.usable <;> unfold copyOffset start blobData <;> split <;> omega

theorem apart (h : r.Valid) (i : Nat) (lt : i < 48) :
    48 ≤ (r.source.base + BitVec.ofNat 64 i - (dest r).base).toNat := by
  apply caller_outside_delta (dest r) (usable h).valid
  intro hit
  have inside := caller_region_contains_offset _ h.source_info.1 i lt
  exact h.separate _ ⟨h.source_info.2.2 _ inside,(usable h).inside _ hit⟩

def Copied (r : PointRow) (m t : Arm64.Memory) :=
  Piece r.scratch (copyOffset r) 48 m t (r.read m)

theorem copied (h : r.Valid)
    (outside : ∀ p : Address, 48 ≤ (p - (dest r).base).toNat → t.cells p = m.cells p)
    (bytes : ∀ i < 48, t.read8 ((dest r).base + BitVec.ofNat 64 i) =
      m.read8 (r.source.base + BitVec.ofNat 64 i)) : Copied r m t := by
  refine ⟨fun p _ away => outside p (caller_outside_delta _ (usable h).valid p away),?_⟩
  have src : readBytes m r.source.base 48 = r.read m := (read_word_bytes m r.source.base).symm
  have span := read_span src
  intro j
  have small : j.val < 48 := by simpa only [ByteArray.size,Vector.size_toArray] using j.isLt
  exact (bytes j.val small).trans (span j)

def move (m : Arm64.Memory) (src dst : Address) :=
  writeWords m dst (fun j => m.read64 (src + BitVec.ofNat 64 (8*j))) 6

theorem moved (h : r.Valid) (m : Arm64.Memory) :
    Copied r m (move m r.source.base (dest r).base) := by
  refine copied h (fun p away => writeWords_outside _ _ _ _ _ away) ?_
  intro i lt
  let k : Fin 8 := ⟨i%8, Nat.mod_lt _ (by decide)⟩
  have sum : 8 * (i/8) + k.val = i := by dsimp [k];omega
  have byte := writeWords_byte m (dest r).base
    (fun j => m.read64 (r.source.base + BitVec.ofNat 64 (8*j))) 6 (i/8) k (by omega) (by decide)
  rw [read64_byte,BitVec.add_assoc,← BitVec.ofNat_add,sum,BitVec.add_assoc,← BitVec.ofNat_add,sum] at byte
  exact byte

#print axioms dest_base
#print axioms usable
#print axioms apart
#print axioms copied
#print axioms moved
end Crypto.Kzg.VerifyBlobKzgProofBatch.Transcript
