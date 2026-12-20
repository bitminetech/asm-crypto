import Proofs.KzgVerifyBlobKzgProofBatch.TranscriptRow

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
open Crypto.Kzg.BatchInverse (residue)
open EthLib.Base.ByteOrder (toLE)

variable {r : Region} {m t : Arm64.Memory} {cap n i : Nat} {y : Bool}

theorem source_usable (ready : Ready r cap n) (lt : i < n) (y : Bool) :
    (source r n i y).Valid ∧ (source r n i y).base.toNat % 8 = 0 ∧
      ∀ p, (source r n i y).Contains p → r.Contains p := by
  have h := Column.usable ready lt (if y then .ys else .zs)
  exact ⟨h.valid,h.aligned,h.inside⟩

theorem scalar_usable (ready : Ready r cap n) (lt : i < n) (y : Bool) :
    Usable r (start n i + pos y) 32 ∧ (scalar r n i y).Disjoint (source r n i y) := by
  have := ready.space
  have limit : 8+(start n i + pos y)+32 ≤ r.bytes := by
    unfold start pos blobData
    split <;> omega
  refine ⟨ready.usable _ _ ?_ limit,fun p hit => ?_⟩
  · unfold start pos blobData
    split <;> omega
  · exact ready.separate (a := (if y then Column.ys else Column.zs).start n + 32 * i) (al := 32)
      (by cases y <;> simp [start,pos,blobData,Column.start] <;> omega) limit p
        ⟨by cases y <;> exact hit.2,hit.1⟩

theorem limbs (m : Arm64.Memory) (p : Address) :
    toLE 32 (residue m p) = readBytes m p 32 := by
  rw [QuotientInDomain.read_scalar,toLE_ofLE]

theorem converted
    (writes : ∀ p, r.Contains p → ¬(scalar r n i y).Contains p → t.cells p = m.cells p)
    (bytes : toLE 32 (residue t (scalar r n i y).base) =
      FrToBytes.referenceBytes (toLE 32 (residue m (source r n i y).base))) :
    Converted r n i y m t := by
  rw [limbs,limbs] at bytes
  exact ⟨writes,read_span bytes⟩

#print axioms source_usable
#print axioms scalar_usable
#print axioms limbs
#print axioms converted
end Crypto.Kzg.VerifyBlobKzgProofBatch.Transcript
