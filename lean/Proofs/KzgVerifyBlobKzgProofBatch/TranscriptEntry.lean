import Proofs.KzgVerifyBlobKzgProofBatch.TranscriptScalar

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

open Crypto.Kzg.BatchInverse (scalar_same)

variable {r : Region} {cap n i : Nat} {y : Bool} {m t u : Arm64.Memory}

theorem Converted.before (h : Converted r n i y t u) (ready : Ready r cap n)
    (lt : i < n) (same : ∀ p, r.Contains p → t.cells p = m.cells p) :
    Converted r n i y m u := by
  obtain ⟨valid,_,inside⟩ := source_usable ready lt y
  have eq := scalar_same (m := t) (n := m) valid (by cases y <;> rfl)
    (fun p hit => same p (inside p hit))
  unfold Converted at h ⊢
  rw [← limbs,eq,limbs] at h
  exact ⟨fun p hit off => (h.writes p hit off).trans (same p hit),h.data⟩

#print axioms Converted.before
end Crypto.Kzg.VerifyBlobKzgProofBatch.Transcript
